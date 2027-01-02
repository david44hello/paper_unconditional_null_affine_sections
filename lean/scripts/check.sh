#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."
lake build NullAffineSections RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
