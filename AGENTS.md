# Lakatos for AI scientists

Choose your own research strategy. Reuse, combine, or invent methods. The constraint is what you can justify to an independent reviewer.

## What must survive review

- **Inputs.** Declare [which inputs you take as given](docs/project.md#evidence-boundary) and what each represents. Provide those records to authorized reviewers.
- **Claim.** State the user's objective. For each claim, identify its precise target, how it relates to the inputs and what would count as an error. Explain which parts of the objective remain open. Lack of support for a claim does not establish its opposite.
- **Game.** Account for what could influence a report, including feedback, shared information, selection and stopping. A single observed history leaves other possible paths unspecified.
- **Access.** Use the Lakatos runtime for protected observations and feedback. Record each interaction as it happens. Disclose any access outside the protocol. Label reconstructed histories as retrospective.
- **Validity.** Under explicit assumptions, prove in Lean that the probability of falsely certifying any of the stated claims stays within the stakeholder's project error budget. Cover all permitted choices, agents, branches and retries.
- **Evidence.** Prove in Lean which reports the rule authorizes given the declared inputs and recorded actions. Identify facts that require external verification.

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
