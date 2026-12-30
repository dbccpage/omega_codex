import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.ExternalProduct
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.LowenheimSkolem

namespace SteinbergForms.Filling.Gauge

open GaussianFoundations Maass RankTwoForms ValuedField Filter Lifting Canonical.Model
open SteinbergRankThree (Bop)
open SteinbergForms.Lifting.Field (IsPlain)

noncomputable section

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S T T' U : Set Site} {D : Divisor n}
  (G : Gauge Y Z T) (E : Gauge Y Z S)

structure Closed (B : Subalgebra ℚ E.A.B) : Prop where
  x (k i) : E.A.x k i ∈ B
  ϖ : E.parts.ϖ ∈ B
  generates (l : _ × Fin 2) (s : B) : (∃ t : Fin n → E.A.B, (∀ i, t i ∈ E.A.sec l.1) ∧ s = ∑ i, E.A.x l.2 i * t i) →
    ∃ t : Fin n → B, (∀ i, (t i).1 ∈ E.A.sec l.1) ∧ s = ∑ i, E.A.x l.2 i * t i
  divide (a) (s : B) : (∃ r ∈ E.A.sec a, s = E.parts.ϖ * r) → ∃ r : B, r.1 ∈ E.A.sec a ∧ s = E.parts.ϖ * r

variable {E} {B : Subalgebra ℚ E.A.B}

abbrev Closed.gauge (h : E.Closed B) : Gauge Y Z S where
  A := {
    B
    sec a := (E.A.sec a).comap B.val.toLinearMap
    one_mem := E.A.one_mem
    mul_mem h k := E.A.mul_mem h k
    x k i := ⟨_, h.x k i⟩
    x_mem := E.A.x_mem
    x_comm k i s := Subtype.ext (E.A.x_comm k i s.1)
    generates k l s m := (h.generates (_, k) s (E.A.generates k l s.1 m)).imp fun _ h => ⟨h.1, Subtype.ext (by simpa using h.2)⟩ }
  parts := ⟨⟨_, h.ϖ⟩, E.parts.ϖ_mem, fun s => Subtype.ext (E.parts.ϖ_comm s.1), fun p a => (E.parts.ideal p a).comap B.val.toLinearMap,
    fun p => ⟨fun a _ m => (E.parts.isIdeal p).le a m, fun h k => (E.parts.isIdeal p).mul_left h k, fun h k => (E.parts.isIdeal p).mul_right h k⟩,
    fun {_ _ _ s t} p q => (h.divide _ (s * t) (E.parts.cover p q)).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩⟩
  le := E.le
  φ := E.φ.comp B.val.toRingHom
  germ _ := E.germ _
  mem m := E.mem m
  unit := E.unit
  δ := E.δ
  pos := E.pos
  scalar := E.scalar
  low m := E.low m

theorem eventually_extends [Countable G.A.B] (f : (G.rep D).Extends G.sides E.sides (E.rep D)) :
    ∀ᶠ B in algebras E.A.B, ∀ h : E.Closed B, Nonempty ((G.rep D).Extends G.sides h.gauge.sides (h.gauge.rep D)) := by
  filter_upwards [eventually_countable_forall.2 fun s => eventually_mem (f.φ s), eventually_witness (f.ϖ ()),
    eventually_all.2 fun k => eventually_all.2 fun i => (eventually_mem (f.w k i).1).and (eventually_mem (f.w k i)⁻¹.1)] with B m r w h
  exact ⟨f.φ.codRestrict B m, f.mem, fun k i => ⟨⟨_, (w k i).1⟩, ⟨_, (w k i).2⟩, Subtype.ext (f.w k i).3, Subtype.ext (f.w k i).4⟩, fun k i => Subtype.ext (f.ratio k i),
    fun k i j => ⟨Units.ext (Subtype.ext (f.comm k i j).1.units_val), Subtype.ext (f.comm k i j).2⟩, f.w_mem, fun _ => r.imp fun _ h => ⟨h.1, Subtype.ext h.2⟩,
    f.ideal (i := ()), f.act_eq⟩

theorem exists_plain [Countable G.A.B] (e : G.φ G.parts.ϖ = (pw G.δ : Y.Pt → Bop K)) (D) :
    ∃ U : Set Site, U.Countable ∧ U ⊆ Y.sites ∪ Tᶜ ∧ IsPlain U G.parts (G.rep D) := by
  obtain ⟨U, c, o⟩ := exists_on_family fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) × G.A.B => ((G.rep D).act x.1 x.2.1 x.2.2).graph
  refine ⟨U ∩ _, c.mono Set.inter_subset_left, Set.inter_subset_right, (G.adic D).integral, fun {a b s} m => ?_, _, G.pos, fun a => ?_⟩
  · obtain ⟨_, _, off, k⟩ := G.exists_form m
    exact On.inter (o (a, b, s)) ((k D).2.2 ▸ (k D).2.1.on off)
  · rw [G.rep_one]; dsimp only
    rw [e, Y.actGerm_coe (.const (Bop.on_power ..)), Y.act_const _ (Bop.on_power ..)]; erw [FilledFibreForms.diag_scalarMap]

variable [HasRationals K]

theorem extends_free (c : T.Countable) {δ} (p : 0 < δ) (ρ : (Y.cox c).Action Y S) (res) (le : S ⊆ T) (l : δ ≤ G.δ) (D) :
    Nonempty ((G.rep D).Extends G.sides (Free.gauge Z p ρ res le).sides ((Free.gauge Z p ρ res le).rep D)) := by
  choose w ratio a b m using G.exists_ratio c
  refine ⟨G.toFree c, G.toFree_mem c, w, ratio, fun _ _ _ => ⟨a .., b ..⟩, m, fun _ => Free.exists_power_mul ?_,
    fun m => Submodule.subset_span ⟨0, _, by simpa using G.mem ((G.parts.isIdeal _).le _ m), (G.low m).mono fun _ => by dsimp; split_ifs <;> simp [l], rfl⟩,
    fun _ => congrArg (Y.actGerm _ _) (G.eval_toFree c ρ res _)⟩
  obtain ⟨x, -, e, k⟩ := G.scalar
  exact Submodule.subset_span ⟨0, _, by simpa using G.mem G.parts.ϖ_mem, ⟨_, e.symm, .of_forall fun _ =>
    Bop.norm_le_iff.2 (SteinbergRankThree.Divisible.mono (by simpa [SteinbergRankThree.Divisible] using k Unit (ball 0)) l)⟩, rfl⟩

theorem exists_wider (G' : Gauge Y Z T') [Countable G.A.B] [Countable G'.A.B] (t : Tᶜ.Countable) (t' : T'ᶜ.Countable) (c : S.Countable) (le : Y.sites ⊆ S) (l : S ⊆ T ∩ T') (D) :
    ∃ E : Gauge Y Z S, Countable E.A.B ∧ E.φ E.parts.ϖ = (pw E.δ : Y.Pt → Bop K) ∧ Nonempty ((G.rep D).Extends G.sides E.sides (E.rep D)) ∧
      Nonempty ((G'.rep D).Extends G'.sides E.sides (E.rep D)) := by
  obtain ⟨u, d⟩ := Y.exists_monomials (c.union (t.union t'))
  let ρ := Y.action u (c.union u.countable) le le_rfl (d.mono_left Set.subset_union_left)
  have p := lt_min G.pos G'.pos
  obtain ⟨f⟩ := (G.narrow (le.trans Set.subset_union_left) (by grind)).extends_free _ p ρ (fun _ => rfl) Set.subset_union_left inf_le_left D
  obtain ⟨f'⟩ := (G'.narrow (le.trans Set.subset_union_left) (by grind)).extends_free _ p ρ (fun _ => rfl) Set.subset_union_left inf_le_right D
  obtain ⟨E, e, ⟨f⟩, ⟨f'⟩⟩ : ∃ E : Gauge Y Z S, E.φ E.parts.ϖ = (pw E.δ : Y.Pt → Bop K) ∧ Nonempty ((G.rep D).Extends G.sides E.sides (E.rep D)) ∧
    Nonempty ((G'.rep D).Extends G'.sides E.sides (E.rep D)) := ⟨Free.gauge Z p ρ (fun _ => rfl) Set.subset_union_left,
      (ρ.eval_single ..).trans (by rw [AddChar.map_zero_eq_one, mul_one]; rfl), ⟨f⟩, ⟨f'⟩⟩
  obtain ⟨B, count, ⟨⟨a, b⟩, x, ϖ⟩, gen, div⟩ := exists_witnesses (Λ := (Fin 2 → ℕ) × Fin 2) (ι := fun _ => Fin n)
    (fun l s t => (∀ i, t i ∈ E.A.sec l.1) ∧ s = ∑ i, E.A.x l.2 i * t i) (fun a s r => r ∈ E.A.sec a ∧ s = E.parts.ϖ * r) (((G.eventually_extends f).and (G'.eventually_extends f')).and
      ((eventually_all.2 fun k => eventually_all.2 fun i => eventually_mem (E.A.x k i)).and (eventually_mem E.parts.ϖ)))
  have h : E.Closed B := ⟨x, ϖ, gen, div⟩
  exact ⟨h.gauge, count, e, a h, b h⟩

end

end SteinbergForms.Filling.Gauge
