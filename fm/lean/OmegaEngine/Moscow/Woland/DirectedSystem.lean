import Aleph.«0.0.0.0.4.FiberObstruction»
/-! Finite directed obstruction sections. Compatibility is always explicit. W-RUN does not execute this section. -/

set_option autoImplicit false
namespace OmegaEngine.Moscow.Woland

universe u v w

structure DirectedIndex where
  I : Type u
  finite : Finite I
  le : I → I → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

structure FiniteSystem (R : Type v) (Q : Type w) where
  idx : DirectedIndex
  carrier : idx.I → Type u
  finiteCarrier : ∀ i, Finite (carrier i)
  restrict : ∀ {i j}, idx.le i j → carrier j → carrier i
  restrict_id : ∀ i x, restrict (idx.refl i) x = x
  restrict_comp : ∀ {i j k} (hij : idx.le i j) (hjk : idx.le j k) (x : carrier k),
    restrict (idx.trans hij hjk) x = restrict hij (restrict hjk x)
  report : ∀ i, Aleph.Report.Report (carrier i) R
  demand : ∀ i, Aleph.Report.Demand (carrier i) Q
  report_compat : ∀ {i j} (h : idx.le i j) (x : carrier j),
    report i (restrict h x) = report j x
  demand_compat : ∀ {i j} (h : idx.le i j) (x : carrier j),
    demand i (restrict h x) = demand j x

structure ObstructionSection {R : Type v} {Q : Type w} (S : FiniteSystem R Q) where
  pair : ∀ i, Option (S.carrier i × S.carrier i)
  isObstruction : ∀ i p, pair i = some p →
    Aleph.Obstruction.O (S.report i) (S.demand i) p.1 p.2
  compat : ∀ {i j} (h : S.idx.le i j) (p : S.carrier j × S.carrier j),
    pair j = some p →
    pair i = some (S.restrict h p.1, S.restrict h p.2)

def NontrivialSection {R : Type v} {Q : Type w}
    {S : FiniteSystem R Q} (σ : ObstructionSection S) : Prop :=
  ∃ i p, σ.pair i = some p ∧
    Aleph.Obstruction.O (S.report i) (S.demand i) p.1 p.2

theorem section_nontrivial_of_witness {R : Type v} {Q : Type w}
    {S : FiniteSystem R Q} (σ : ObstructionSection S)
    {i : S.idx.I} {p : S.carrier i × S.carrier i}
    (hp : σ.pair i = some p) : NontrivialSection σ :=
  ⟨i, p, hp, σ.isObstruction i p hp⟩

end OmegaEngine.Moscow.Woland
