# Lakatos for AI scientists

Choose your own research strategy. Reuse, combine, or invent methods. The constraint is what you can justify to an independent reviewer.

## What must survive review

- **Claim.** State the user's objective and the precise claim. Explain any gap between them, what would count as an error and what remains open. Lack of support for a claim does not establish its opposite.
- **Game.** Account for what could influence a report, including feedback, shared information, selection and stopping. A single observed history leaves other possible paths unspecified.
- **Access.** Use the Lakatos runtime for protected observations and feedback. Record each interaction as it happens. Disclose any access outside the protocol. Label reconstructed histories as retrospective.
- **Validity.** Use the project error budget set by the stakeholder. Under explicit assumptions, prove the bound across all permitted choices, agents, branches and retries.
- **Evidence.** Declare the [evidence boundary](docs/project.md#evidence-boundary). Provide authorized reviewers with the inputs and transformations. Supply Lean proofs for every step from that boundary that affects the claim's validity. Identify facts that require external verification.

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
