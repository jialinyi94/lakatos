# Lakatos for AI scientists

Choose your own research strategy. Reuse, combine, or invent methods. The constraint is what you can justify to an independent reviewer.

## What must survive review

- **Claim.** Preserve the user's question. State exactly what you established, what would count as an error, and what remains open. Lack of support for a claim does not establish its opposite.
- **Game.** Account for what could influence a report, including feedback, shared information, selection and stopping. A single observed history leaves other possible paths unspecified.
- **Validity.** Prove the requested guarantee under explicit assumptions. A project-wide limit covers the combined reporting opportunities of all agents and branches. The proof must cover the choices the study allows.
- **Evidence.** Connect the reported result to the observations and the rule actually used. Give a reviewer a way to check the proof and reproduce the result while preserving access restrictions. Identify which facts require verification outside Lean.

[Project handoff and review](docs/project.md) · [A worked project with two claims and one budget](LakatosExamples/Monitoring/README.md)

## Worked decisions

These examples illustrate different ways to meet those obligations. None prescribes a workflow.

- [When should exploration give way to a forward test?](docs/examples.md#when-is-a-model-ready-for-a-forward-test)
- [How can two feedback rules form one game?](docs/examples.md#can-one-mechanism-give-a-hint-and-then-test-a-claim)
- [Can we show the agent the entire validation table?](docs/examples.md#who-gets-to-see-the-table)
- [Which feedback helps discovery at the same risk?](docs/examples.md#when-should-the-agent-get-an-answer)
- [Can agents keep proposing new claims?](docs/examples.md#what-if-the-next-claim-is-unknown)
- [Which theorem matches the intended improvement?](docs/examples.md#what-does-an-improvement-mean)

[Mathematical definitions](docs/design.md) · [Local execution and replay](docs/runtime.md) · [Library and tests](docs/design.md#11-library-and-tests)
