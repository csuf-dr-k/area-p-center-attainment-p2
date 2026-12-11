# Exact Attainment and Minimum Cardinality for p = 2

This repository contains mathematical and formally verified
proofs for the Euclidean planar p-center problem in the unit
square with two facilities.

## Mathematical results

The exact optimal covering radius is sqrt(5)/4.

A finite demand set of five points attains this radius.

Every demand set containing at most four points can be
covered by two disks of a strictly smaller radius.

Consequently, the minimum cardinality of an attaining
finite demand set is exactly five.

## Authoritative formal proof

Source:

    P2MinimalityStandalone_corrected.lean

Namespace:

    P2ExactAttainment

Principal theorems:

- P2ExactAttainment.p2_exact_attainment
- P2ExactAttainment.at_most_four_strictly_better
- P2ExactAttainment.no_at_most_four_attainment
- P2ExactAttainment.five_witness_is_cardinality_minimal

The proof is not restricted to a finite candidate-location
grid or a prescribed competing facility configuration.

## Mathematical exposition

The `proof/` directory contains the accompanying
mathematical proof in LaTeX and PDF formats.

## Reproducibility

Requirements:

- Linux
- Git
- Bash
- Python 3
- GNU time and coreutils
- Elan (Lean toolchain manager)
- Internet access for initial dependency installation

The Lean toolchain is pinned to v4.37.0-rc1.

Mathlib is pinned to commit:

    31ce06eaadf4a200c0e1407c5f10953cf606b8f8

All transitive dependencies are pinned in
`lake-manifest.json`.

From the repository root, execute:

    ./verify.sh

The script verifies source integrity, installs the pinned
dependencies, checks their revisions, builds the formal
proof, and performs an axiom audit.

Expected final output:

    AXIOM AUDIT: PASS (8/8)
    P2 EXACT ATTAINMENT AND MINIMALITY: PASS

For an independent clean-room verification, execute the
script from a fresh clone of the repository.

No proprietary optimization software, external certificate
generator, or AI service is required.

## Trusted axioms

The eight audited theorem declarations depend only on:

- propext
- Classical.choice
- Quot.sound

No sorryAx or additional compiler-trust axiom occurs in
the audited theorem dependencies.

## Verification evidence

The `verification/` directory contains the original
successful local compilation and axiom-audit output,
together with the verification environment and checksums.

The recorded local verification used an already populated
Mathlib cache.

Local verification results:

- Build wall-clock time: 15.70 seconds.
- Build maximum resident set size: 6,408,284 KiB.
- Axiom audit wall-clock time: 4.48 seconds.
- Axiom audit maximum resident set size: 6,093,968 KiB.

These measurements exclude dependency installation and
are not clean-room performance measurements.

## Source integrity

The authoritative Lean proof is preserved byte-for-byte
from the previously verified research package.

Its SHA-256 checksum is:

    c85fcae44ee7a748e4a3d9b2dcd4e85757c8a6d56a22762a379052bea72771e6

Additional proof-file checksums are recorded in
`SHA256SUMS.txt`.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
