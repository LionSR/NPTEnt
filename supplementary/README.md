# Supplementary Materials

The materials in `supplementary/` provide secondary context for understanding the research, formalization architecture, and APP publication verification. Under the Agentic Publication Protocol (APP 1.1.0), [`paper/`](../paper/), [`code/`](../code/), and [`data/`](../data/) are the scientific ground truth; files here are secondary context.

## Contents

- [`validation-report.md`](validation-report.md) — Full APP 1.1.0 validation report for release `v1.1.0` (structure, links, factual consistency, executed Python/Lean/blueprint/LaTeX checks, privacy sweep, and paper-agent smoke test).
- [`paper-agent-test.md`](paper-agent-test.md) — Transcript and evaluation of a fresh read-only paper-agent smoke test rooted at the repository root.
- [`docs/`](docs/) — Detailed mathematical research notes, formalization guides, and paper-gap notes:
  - **Formalization guides:** [`proof-digestion.md`](docs/proof-digestion.md), [`formalization-roadmap.md`](docs/formalization-roadmap.md), [`project_conventions.md`](docs/project_conventions.md), [`qiclean-api-audit.md`](docs/qiclean-api-audit.md), [`qiclean-upstream-integration.md`](docs/qiclean-upstream-integration.md), [`finite-copy-undistillability.md`](docs/finite-copy-undistillability.md).
  - **Certificate and construction notes:** [`certificate-check.md`](docs/certificate-check.md), [`certificate-symmetry.md`](docs/certificate-symmetry.md), [`additional-candidates.md`](docs/additional-candidates.md), [`example-families.md`](docs/example-families.md), [`symmetric-power-certificates.md`](docs/symmetric-power-certificates.md), [`four-choi-harmonics.md`](docs/four-choi-harmonics.md), [`exterior-six.md`](docs/exterior-six.md), [`qutrit-flag-certificate.md`](docs/qutrit-flag-certificate.md), [`qutrit-multiplicities.md`](docs/qutrit-multiplicities.md), [`dimension-compression.md`](docs/dimension-compression.md), [`low-dimensional-certificates.md`](docs/low-dimensional-certificates.md).
  - **Qutrit endpoint witness studies (supplementary exploratory/exact notes on $(2I-F)^{\otimes N}$):** [`qutrit-werner-endpoint.md`](docs/qutrit-werner-endpoint.md) and companion `docs/qutrit-werner-*.md` notes.
  - **Paper-gap notes (`texra-blueprint`):** [`docs/paper-gaps/`](docs/paper-gaps/) (`policy.tex`, `template.tex`, `command.tex`), built to [sirui-lu.com/NPTEnt/paper-gaps/](https://sirui-lu.com/NPTEnt/paper-gaps/).

## Other project context at repository root

- [`blueprint/`](../blueprint/) — Lean 4 dependency blueprint sources (`blueprint/src/chapter/ch01.tex`), compiled to [sirui-lu.com/NPTEnt/blueprint/](https://sirui-lu.com/NPTEnt/blueprint/).
- [`home_page/`](../home_page/) — Lightweight static HTML landing page deployed to [sirui-lu.com/NPTEnt/](https://sirui-lu.com/NPTEnt/).
