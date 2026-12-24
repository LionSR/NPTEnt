#!/bin/sh
# Check the independent families of qutrit Choi tables in succession.
set -eu
export LEAN_NUM_THREADS=1

lake build NPTEnt.QutritChoi.Forms.Part27
lake build NPTEnt.QutritChoi.Radii.Part27
lake build NPTEnt.QutritChoi.DiagonalSeed
lake build NPTEnt.QutritChoi.Scores.Part27
lake build NPTEnt.QutritChoi.Readings.Part11
lake build NPTEnt.QutritChoi.WeightBounds
lake build NPTEnt.QutritChoi.MatrixPreparation
lake build NPTEnt.QutritChoi
