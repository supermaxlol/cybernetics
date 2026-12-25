# Cybernetics

This repository was formerly named OpenWorldRecursiveViabilityLib.

## How can a system keep going while it and its world change?

Imagine a ship sailing across an ocean. The weather changes. The ship wears out. The crew learns, fuel is used, and repairs take money. Every voyage leaves the ship in a different condition for the next one.

Our research asks how a system can keep its ability to continue while changing its own parts, decisions and understanding of the world.

The ship is a way to picture the problem. We study mathematical models of these processes in Lean, a tool that checks proofs. We also run simulations and examine real data to see which ideas hold up in particular settings.

## 1. The ship and its world change together

A storm that threatens a small boat may be manageable for a larger ship. The same storm can become dangerous again if the larger ship has a damaged engine.

The storm has physical properties. Its significance for the ship depends on the ship's condition, its resources and the actions available to the crew.

The ocean can change on its own. The ship can also affect parts of its surroundings. What happens on the next voyage depends on both.

This is why we study the relationship between a system and its surroundings over time.

## 2. The ship must renew itself to keep sailing

The ship uses fuel, wears down its engine and needs repairs. The crew replaces parts and learns from experience. The ship can continue as an organised system even as its parts change.

A company faces a similar problem. It may earn more today by postponing maintenance. If it keeps doing so, it can lose the capacity to earn tomorrow.

We call the ability to keep operating within stated safety limits **viability**. A system can be safe at this moment and still have no safe way forward. A ship with fuel for one hour needs a reachable place to refuel.

## 3. Each decision shapes the next one

The central formula is

\[
\boxed{S_{t+1}=T(S_t,\Gamma(S_t),\xi_t)}
\]

Read it as the next condition of the system depends on its current condition, the action it chooses and what happens around it.

| Symbol | On the ship |
|---|---|
| \(S_t\) | The ship's condition now, including its resources, records and rules |
| \(\Gamma(S_t)\) | The action chosen from that condition |
| \(\xi_t\) | Events such as weather and unexpected damage |
| \(T\) | How the action and events change the ship |
| \(S_{t+1}\) | The condition inherited by the next decision |

The next round begins from that new condition. Past repairs, losses and decisions can affect what is possible now.

The formula describes a repeating process. By itself, it does not guarantee survival.

## 4. The ship can revise its understanding

Suppose the crew calls a hull safe whenever it sees no cracks. An inspection later finds corrosion inside the metal.

The crew may revise its definition of a safe hull to include internal corrosion. That change can alter which voyages are allowed, which inspections are ordered and which repairs receive funding.

The repairs change the ship. Later inspections may reveal that the revised rule also needs work.

```text
Ship and ocean change
        ↓
New evidence challenges the old definition
        ↓
The crew reviews the definition and rules
        ↓
Different decisions change the ship
        ↓
The changed ship produces new evidence
        ↺
```

We call this line of work **Reflexive Ontology and Institutional Evolution**. It studies how the categories used to understand a system can change, and how decisions based on those categories can affect the world.

Calling a corroded hull safe cannot repair it. A definition can guide action, and the physical result can show where the definition was inadequate.

## 5. The ship must decide what to maintain

Suppose the ship has spare money. It could repair the hull, upgrade radar, train the crew or keep the money for an emergency.

The best choice depends on the situation. Better radar helps little if the engine cannot move the ship in time. A repair may help now and leave too little cash for the next stop.

Some models in this repository compare choices while preserving a safe way forward. A finite model also establishes a policy that minimises worst case discounted costs among safe policies under its assumptions.

The richer ship and market models do not yet have that same general optimality result. Growth and upgrades can bring new maintenance costs, so keeping the current equipment can be a reasonable choice.

## 6. The ship checks its predictions

Imagine the captain expects a storm to cause little damage. The damage turns out to be serious.

A checking function, called the **Watcher** in some models, compares the prediction with the observation. The crew can then investigate the measurements, the forecast and the condition of the hull.

Checking takes time and resources. A warning helps only if the crew has a way to respond.

The five-organ proposal studies several functions, including memory, checking, restraint, exposure and attention. The studies do not establish that every viable system needs five separate organs. Several proposed benefits failed their tests.

## 7. What the proofs establish

The viability results give conditions under which a policy can keep a modeled system within safe limits indefinitely. The guarantee applies to the disturbances covered by the model and requires a viable starting state.

Other modules represent changes to models and definitions. Worked examples show how safety can be preserved across revisions when the required conditions hold.

A real ship may encounter damage outside the model. Lean checks what follows from the assumptions. Evidence is needed to judge whether those assumptions fit the ship.

## 8. What the data tells us

We test particular ideas using simulations and records from banks, firms and biological systems, among other settings. Some proposed patterns held up in their tests. Others failed or were withdrawn.

The [empirical research index](EMPIRICAL_INDEX.md) links reports, scripts and data sources. It also points to studies in the other research repositories. Some large source archives are hosted separately.

## Where to go next

- [Empirical research index](EMPIRICAL_INDEX.md) for studies and data sources
- [Core map](CORE_MAP.md) for the main Lean modules and their assumptions
- [Reflexive Ontology foundations](ROIE_FOUNDATIONS.md) for changing definitions and rules
- [Technical README](TECHNICAL_README.md) for the full module guide, build instructions and detailed results
- [Mathematical paper](paper/README.md) for the formal treatment of infinite horizon survival
- [Economy repository](https://github.com/supermaxlol/Lean-verified-equilibrium-existence-for-interest-free-ownership-economies) for interest-free ownership economies
- [Formula repository](https://github.com/supermaxlol/endogenous-reproduction-formula) for the reproduction formula

The three repositories are not yet joined by one theorem.

The question connecting these pieces is how a system can keep its capacity to act while renewing its resources and checking whether its understanding still fits the world.
