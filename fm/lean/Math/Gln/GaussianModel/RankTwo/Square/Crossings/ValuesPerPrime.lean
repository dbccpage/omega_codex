import Gln.GaussianModel.RankTwo.Square.Crossings.DepthUnit

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Sheaf Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ι : Type} [Finite ι]
  {p : RayPrime} {v v' : L.Place} {u u' : ℝ} {Z : Flow} {F : SubField L}

theorem exists_pack_act (Q : Square Θ) (ρ : Acts Z F) [Nonempty ι] {X Y : L.Sub ι} (x : F X) (y : F Y) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧
    ∀ W ∈ [X, Y], F (pack Φ W) ∧ Indep W Φ ∧ ∀ t, Indep (ρ t W) Φ ∧ ρ t (pack Φ W) = pack Φ (ρ t W) := by
  obtain ⟨S, s, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨Φ, p, c, o⟩ := Q.curve.C.ample.exists_packing ι s
  have n := Q.curve.C.neutral c; have m : F Φ := ρ.constants_le n
  refine ⟨Φ, p, n, fun W h => ?_⟩
  obtain ⟨z, k⟩ : F W ∧ On S W := by rcases List.mem_pair.1 h with rfl | rfl <;> trivial
  exact ⟨Class.pack _ m z, On.indep_compl k o, fun t => ⟨On.indep_compl (ρ.on _ z k) o,
    by rw [pack, pack, (ρ t).map_map _ (Class.inf _ m (Class.comap _ z)), (ρ t).map_inf m (Class.comap _ z), (ρ t).map_comap _ z, ρ.const t n]⟩⟩

theorem exists_pack_tr (Q : Square Θ) [Nonempty ι] {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧
    ∀ W ∈ [X, Y], Θ.field (pack Φ W) ∧ Indep W Φ ∧ ∀ t, Indep (Θ.tr t W) Φ ∧ Θ.tr t (pack Φ W) = pack Φ (Θ.tr t W) := Q.exists_pack_act Θ.cover.act x y

theorem dist_val_pack {Φ : L.Sub (ι ⊕ Unit)} {X Y : L.Sub ι} (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) (j : Indep Y Φ) :
    dist (val v (pack Φ X)) (val v (pack Φ Y)) = dist (val v X) (val v Y) / Nat.card ι :=
  let x : PPoint (Neutral : Class L) ⊤ (Fib v) := ⟨fun X => val v X, le_top, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _, fun f _ => val_map v f⟩
  (congrArg₂ dist (x.map_pack n p trivial i) (x.map_pack n p trivial j)).trans ((x.isPacking n p).dist_pack (indep_val v i) (indep_val v j))

private theorem mem_periods (Q : Square Θ) (ρ : Acts Z F) {z} (h : ∀ X : L.Sub Unit, F X → dist (val v (ρ z X)) (val v X) = 0) : z ∈ ρ.periods v := fun ι _ X x => by
  cases isEmpty_or_nonempty ι
  · ext x; simp [Subsingleton.elim x 0]
  obtain ⟨Φ, p, n, k⟩ := Q.exists_pack_act ρ x x
  obtain ⟨x, i, a⟩ := k X (by simp)
  simpa [(a _).2, dist_val_pack p n (a _).1 i, Nat.card_pos.ne'] using h _ x

variable (Θ) in
def SameValues (v v' : L.Place) (s : Posn) : Prop :=
  ∀ X Y : L.Sub Unit, Θ.field X → Θ.field Y → dist (val v' X) (val v' Y) = dist (val v (Θ.tr s X)) (val v (Θ.tr s Y))

namespace OnOrbit
variable [HasCopies L] (o : Q.OnOrbit p v u)
include o

private theorem exists_reference : ∃ (f : L.Sub Unit → L.Sub Unit → ℝ) (θ : Q.O.Z), ∀ {v u}, Q.OnOrbit p v u → ∃ s, s * θ * s⁻¹ ∈ Q.frobClass p ∧
    s * θ * s⁻¹ ∈ Q.O.N.act.periods v ∧ ∀ X Y, Q.O.N.field X → Q.O.N.field Y → dist (val v X) (val v Y) = f (Q.O.N.act s X) (Q.O.N.act s Y) := by
  obtain ⟨f, θ, pos, per, h⟩ := o.hasOrbit.reference ‹_›
  refine ⟨f, θ, fun {v u} o => (h v ?_).imp fun s h => ?_⟩
  · filter_upwards [(Q.ae_orbitOrd p).filter_mono inf_le_right, o.tendsto_ord.eventually (lt_mem_nhds o.unit_pos)] with v k l
    replace l := pos_of_mul_pos_right l (log_prime_pos p).le
    exact pos_of_mul_pos_right (l.trans_eq (k l).2.1) (Nat.cast_nonneg _)
  have k : s * θ * s⁻¹ ∈ Q.O.N.act.periods v := Q.mem_periods _ fun X x => by
    rw [h _ _ (Q.O.N.act.mem _ x) x, ← Q.O.N.act.mul_apply _ _ x, inv_mul_cancel_right, Q.O.N.act.mul_apply _ _ x, per _ (Q.O.N.act.mem _ x)]
  obtain ⟨z, m, e⟩ := o.stab_big
  exact ⟨Flow.eq_of_mem_zpowers (e ▸ Q.mem_stab_big k) (by simpa [pos_of_frobClass m]) (pos_of_frobClass m ▸ (log_prime_pos p).ne') ▸ m, k, h⟩

theorem period : posFlow.of p.frob ∈ Θ.cover.act.periods v := fun _ _ X x => by
  obtain ⟨f, θ, h⟩ := o.exists_reference
  obtain ⟨s, m, k, -⟩ := h o
  rw [← k _ X (Q.O.le x), Q.act_eq_tr_proj (mem_of_frobClass m) x, o.hasOrbit.proj_eq m]

theorem same_period : SameValues Θ v v p.frob := fun X Y x y => (congrArg₂ dist (o.period _ X x) (o.period _ Y y)).symm

theorem exists_same (o' : Q.OnOrbit p v' u') : ∃ s, SameValues Θ v v' s := by
  obtain ⟨f, θ, h⟩ := o.exists_reference
  obtain ⟨s, m, -, e⟩ := h o; obtain ⟨s', m', -, e'⟩ := h o'
  have k := o.hasOrbit.mem_of_conj (g := s' * s⁻¹) m (by simpa [mul_assoc] using m')
  refine ⟨Q.O.proj (s' * s⁻¹), fun X Y x y => ?_⟩
  rw [← Q.act_eq_tr_proj k x, ← Q.act_eq_tr_proj k y]
  replace x := Q.O.le x; replace y := Q.O.le y
  rw [e' _ _ x y, e _ _ (Q.O.N.act.mem _ x) (Q.O.N.act.mem _ y), ← Q.O.N.act.mul_apply _ _ x, ← Q.O.N.act.mul_apply _ _ y, inv_mul_cancel_right]

end RankTwoForms.Square.OnOrbit
