#!/bin/sh
# Check the independent ququart certificate tables in succession to limit peak memory.
set -eu
export LEAN_NUM_THREADS=1

lake build NPTEnt.FourChoi.Grams.Layer7
lake build NPTEnt.FourChoi.Harmonics.Layer7Part3
lake build NPTEnt.FourChoi.Contractions.Step6
lake build NPTEnt.FourChoi.WitnessCoordinates
lake build NPTEnt.FourChoi.FullForms
lake build NPTEnt.FourChoi.Dimensions

