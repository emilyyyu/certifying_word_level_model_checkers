FROM gcc:12-bookworm
RUN apt-get update && apt-get install -y --no-install-recommends gperf python3 cmake && rm -rf /var/lib/apt/lists/*
WORKDIR /avr
RUN mkdir deps && git clone --depth 1 --branch Yices-2.6.4 https://github.com/SRI-CSL/yices2.git deps/yices2 \
    && cd deps/yices2 && autoconf && ./configure && make -j4 \
    && cd build && if [ ! -d x86_64-pc-linux-gnu-release ]; then \
         ln -s "$(basename "$(dirname "$(find . -type d -name dist)")")" x86_64-pc-linux-gnu-release; fi
RUN git clone https://github.com/hwmcc/btor2tools.git deps/btor2tools \
    && cd deps/btor2tools && git checkout d33c73ff1d173f1bfac8ba6b1c6d68ba62c55f8e \
    && ./configure.sh --static && make -C build -j4
COPY certifying-avr.patch /tmp/certifying-avr.patch
# Clone into a separate directory so dependency layers remain cached.
RUN git init /src && cd /src \
    && git remote add origin https://github.com/aman-goel/avr.git \
    && git fetch --depth 1 origin 9a76dc632066c4416cebccda3a4974a4f8adede8 \
    && git checkout --detach FETCH_HEAD \
    && git apply /tmp/certifying-avr.patch && cp -a . /avr/ \
    && test -s /avr/avr.py && test -s /avr/src/reach/btor2_certificate.h
# Minimal BTOR2/Yices build: MathSAT, Boolector, Yosys and VMT are unnecessary.
RUN sed -i 's/^#define ENABLE_VMT$/\/\/ disabled: ENABLE_VMT/' src/vwn/vwn.h \
    && sed -i -e 's/ENABLE_VMT   := 1/ENABLE_VMT   := 0/' \
              -e 's/ENABLE_BT := 1/ENABLE_BT := 0/' \
              -e 's/ENABLE_M5 := 1/ENABLE_M5 := 0/' src/makefile.include \
    && make -C src -j4 vw da && make -C src -j4 CONFIG_Y2=1 re
ENTRYPOINT ["python3", "/avr/avr.py"]
