import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.FractionPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.NumeratorDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TupleOverCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
variable {P R Ω : Type} [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h : Deg H} {ω : Windows} {𝓞 : Set (Deg H)}
local notation "I" => ℕ × ℕ × ℕ

theorem exists_broad_on {w} (h : X.Effective w) {U : Set Site} (many : U.Infinite) : ∃ t, IsUnit t ∧ Y.IsBroad w t ∧ Lies U t := by
  obtain ⟨t, unit, a, b, p, q, le, k⟩ := h Y
  obtain ⟨S, -, count, on⟩ := (Nominal.lies t).exists_countable
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 count
  obtain ⟨g, e⟩ := Site.exists_extend count ((Subtype.val_injective.comp (many.natEmbedding _).injective).comp_injOn inj)
  exact ⟨g • t, unit.map (MulSemiringAction.toRingHom _ _ g), ⟨a, b, p, q, le, fun s m => by simpa using Y.hasSwaps.copy g (k _ (Y.hasSwaps.copy g⁻¹ m))⟩,
    lies_smul_iff.2 (on.mono fun s m => Set.mem_of_eq_of_mem (s := U) (e s m) (Subtype.prop _))⟩

set_option maxHeartbeats 800000 in
theorem exists_right {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H} {B : Ground} {A : B.Tame tripleUltrafilter} {Q : Inner Y H A} {F : Q.Folding deg} {splits} {p : Q.Poles splits} {a v}
    (k : F.IsFraction p 𝓞 a) (pole : p.Mem v 1) (units : ∀ {u y}, p.Mem u y → IsUnit y.1) {U : Set Site} (many : U.Infinite) (eff : ∀ u ∈ 𝓞, X.Effective ↑(v - u))
    (left : ∀ {a y}, Joins a (a + v) (fun _ => y) → IsUnit y → ∃ w : Matrix (Fin (Q.n a)) (Fin (Q.n (a + v))) (Op A.L), w * Q.act a (a + v) (fun _ => y) = Q.act a a 1) :
    ∃ (i l : ρ) (C : Matrix (Fin (Q.n (deg l))) (Fin (Q.n (deg l))) (Op A.L)) (x : Matrix (Fin (Q.n (deg i))) (Fin (Q.n (deg l))) (Op A.L)) (y : Y.Ring) (s : _),
      letI c := (F.row l * C * F.col l) () (); letI e (i) := Q.act (deg i) (deg i + v) fun _ => (1 : Subring.center Y.Ring)
      Lies U y ∧ (p.Fraction (deg l) (deg l) C ∧ Joins (deg l) (deg l + v) (fun _ => y) ∧ e l * C = Q.act _ _ fun _ => y) ∧
      (p.Fraction (deg l) (deg i) x ∧ Joins (deg l) (deg i + v) s ∧ e i * x = Q.act _ _ s) ∧ a * c = (F.row i * x * F.col l) () () ∧ ∃ w, a * (w * c) = a ∧ w * c * c = c := by
  let E (i l) (x : Matrix (Fin (Q.n (deg i))) (Fin (Q.n (deg l))) (Op A.L)) := (F.row i * x * F.col l) () ()
  have mul {r i l} (x : Matrix (Fin (Q.n (deg r))) (Fin (Q.n (deg i))) (Op A.L))
      (y : Matrix (Fin (Q.n (deg i))) (Fin (Q.n (deg l))) (Op A.L)) (e : Q.act (deg i) (deg i) 1 * y = y) : E r i x * E i l y = E r l (x * y) := by
    refine (Fintype.sum_unique fun t => (F.row r * x * F.col i) () t * (F.row i * y * F.col l) t ()).symm.trans
      (Matrix.mul_apply.symm.trans (congrFun₂ (show _ = F.row r * (x * y) * F.col l from ?_) () ()))
    conv_rhs => rw [← e, ← F.col_row]
    simp only [Matrix.mul_assoc]
  obtain ⟨i, l, x, old, above, rfl, u, inside, y, s, m, j, e⟩ := k
  have c := F.isConvex l; have fix := old.one
  have cancel {a : Deg H} (c : Limit.IsConvex a.1) {k} {x z : Matrix (Fin (Q.n a)) (Fin k) (Op A.L)}
      (e : Q.act a (a + u) (fun _ => y) * x = Q.act a (a + u) (fun _ => y) * z) : Q.act a a 1 * x = Q.act a a 1 * z :=
    (p.inv m c).elim fun W k => by rw [← k.2.1, Matrix.mul_assoc, e, Matrix.mul_assoc]
  obtain ⟨t, inj, broad, on⟩ := exists_broad_on (Y := Y) (eff u inside) many
  have up (i) := Inner.Poles.joins pole (F.isConvex i)
  have jy : Joins (deg l) (deg l + v) fun _ => y.1 * t := ⟨c, (up l).2, fun _ => by rw [add_sub_cancel_left]; exact broad.mem (p.isConvex pole) (by simp) (p.sec m)⟩
  have js : Joins (deg l) (deg i + v) fun q => s q * t := ⟨c, (up i).2, fun q => broad.mem (by
    rw [add_sub_right_comm]; exact Divisors.add_mem above (p.isConvex pole)) (le_of_eq ((Submodule.coe_add ..).symm.trans (congrArg _ (by abel)))) (j.mem q)⟩
  obtain ⟨C, frac, val⟩ := Inner.Poles.exists_fraction pole c jy
  obtain ⟨W, left⟩ := left jy ((units m).mul inj)
  have idem := (Q.mul (.one c) (.one c)).trans (by rw [mul_one])
  have first := (mul (r := l) (W * Q.act (deg l) (deg l + v) fun _ => (1 : Subring.center Y.Ring)) _ frac.one).trans
    (congrArg _ (show _ = Q.act (deg l) (deg l) 1 by rw [Matrix.mul_assoc, val, left]))
  have whole : x * Q.act (deg l) (deg l) 1 = x := by
    simpa only [← Matrix.mul_assoc, fix] using cancel (F.isConvex i) (x := x * Q.act (deg l) (deg l) 1) (z := x) (by rw [← Matrix.mul_assoc, e, Q.mul (.one c) j, mul_one])
  have comm (s : I → Y.Ring) : s * (fun _ => (1 : Subring.center Y.Ring).1) = (fun _ => (1 : Subring.center Y.Ring).1) * s := Commute.one_right s
  have y₁ := Inner.Poles.joins m (up i).2
  have i₁ : Joins (Y := Y) (deg i + u) (deg i + v + u) fun _ => (1 : Subring.center Y.Ring).1 := ⟨j.2, y₁.2, by rw [add_sub_add_right_eq_sub]; exact (up i).mem⟩
  have s₁ : Joins (deg l + v) (deg i + v + u) s := ⟨(up l).2, y₁.2, by rw [add_right_comm, add_sub_add_right_eq_sub]; exact j.mem⟩
  have k := cancel (up i).2 (x := Q.act (deg i) _ (fun _ => (1 : Subring.center Y.Ring)) * (x * C)) (z := Q.act _ _ fun q => s q * t) (by
    rw [← Matrix.mul_assoc, Q.mul (up i) y₁, comm, ← Q.mul (Inner.Poles.joins m (F.isConvex i)) i₁]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ x, e, ← Matrix.mul_assoc, Q.mul j i₁, ← comm, ← Q.mul (up l) s₁]
    rw [Matrix.mul_assoc, val, Q.mul jy s₁, Q.mul js y₁]
    exact congrArg _ (funext fun q => (Commute.left_comm (Subring.mem_center_iff.1 y.2 (s q)) t)))
  rw [← Matrix.mul_assoc, Q.mul (up i) (.one (up i).2), Q.mul js (.one (up i).2), one_mul, one_mul] at k
  have one : Q.act (deg i) (deg i) 1 * (x * C) = x * C := by rw [← Matrix.mul_assoc, fix]
  exact ⟨i, l, C, x * C, y.1 * t, _, on.of fun γ e => by rw [smul_mul', Ends.smul_central, e], ⟨frac, jy, val⟩, ⟨⟨Inner.mul_mem old.mem frac.mem, one, _, _, _, pole, js, k⟩, js, k⟩,
    mul x C frac.one, _, (congrArg (E i l x * ·) first).trans ((mul _ _ idem).trans (congrArg _ whole)), (congrArg (· * E l l C) first).trans ((mul _ _ frac.one).trans (congrArg _ frac.one))⟩

section
variable {M : Y.Mod H} {Z : Products.GradedSubmodules M} {B : Ground} {A : B.Tame tripleUltrafilter} [OpField R] [OpField Ω] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {N : Sites T A}
  {φ : R →ₒ Ω} {W : Yoneda.Plane Ξ φ T.reserved} (V : Piece N Z ω o h n) {p : V.inner.Poles N.splits} (spans : Sites.IsSpanning N W V.Q o) (pole : p.Mem (T.deg 1) 1)
  (units : ∀ {u y}, p.Mem u y → IsUnit y.1) (many : B.shared.Infinite) (eff : ∀ u ∈ 𝓞, X.Effective ↑(T.deg 1 - u))
include spans pole units many eff

omit spans units many eff in
theorem Piece.entry_mem {i l x s} (k : p.Fraction (ω.deg d h l) (ω.deg d h i) x) (j : Joins (ω.deg d h l) (ω.deg d h i + T.deg 1) s)
    (e : V.inner.act (ω.deg d h i) (ω.deg d h i + T.deg 1) (fun _ => (1 : Subring.center Y.Ring)) * x = V.inner.act _ _ s) : (V.G.row i * x * V.G.col l) () () ∈ V.letters p :=
  ⟨.inr ⟨i, l, x, k, rfl⟩, _, Piece.isPolar_entry (V := V) (p := p) pole (T.nonneg zero_le_one) k.one j e⟩

theorem Piece.exists_cleared {a} (k : V.G.IsFraction p 𝓞 a) (lies : Lies B.sites a) :
    ∃ c, (c ∈ V.letters p ∧ Lies B.sites c) ∧ (a * c ∈ V.letters p ∧ Lies B.sites (a * c)) ∧ Pairs.IsOver A a c (a * c) := by
  obtain ⟨i, l, C, x, y, s, on, ⟨frac, j, val⟩, last, e, inv⟩ := exists_right k pole units (many.preimage (f := N.site) (B.disjoint.subset_compl_left.trans N.range_site.ge)) eff
    fun j u => exists_left_unit V spans (m := 1) j u (by rw [Nat.cast_one, Prod.mk_one_one])
  have sites := (lies_entry V pole on frac.one j val).mono (Set.union_subset_union_right _ (Set.image_preimage_subset ..))
  have first := V.entry_mem pole frac j val
  have own : a ∈ V.G.ops p := let ⟨i, l, x, f, _, e, _⟩ := k; .inr ⟨i, l, x, f, e⟩
  exact ⟨_, ⟨first, sites⟩, ⟨Set.mem_of_eq_of_mem e (V.entry_mem pole last.1 last.2.1 last.2.2), (lying _ _).mul_mem lies sites⟩, (V.plain p).isLocal own, (V.plain p).isLocal first.1, rfl, inv⟩

theorem Piece.exists_polar_letters {count letters k : ℕ} {t η α r} {a : Fin count → Op A.L} (le : count + count ≤ letters) (each : ∀ i, V.G.IsFraction p 𝓞 (a i) ∧ Lies B.sites (a i))
    (decide : Decide A (fun _ : Unit => V.plain p) t (fun _ => a) (2 * η) α k {()} r) (η0 : 0 ≤ η) :
    ∃ b : Fin letters → Op A.L, (∀ i, b i ∈ V.letters p ∧ Lies B.sites (b i)) ∧ Decide A (fun _ : Unit => V.plain p) t (fun _ => b) η α k {()} r := by
  choose c first second ratio using fun i => V.exists_cleared spans pole units many eff (each i).1 (each i).2
  obtain ⟨m, rfl⟩ := exists_add_of_le le
  have last := @Decide.fractions _ _ _ _ _ _ _ _ N.splits _ _ _ _ _ (fun _ => Fin.append (Fin.append c (a * c)) (0 : Fin m → _)) @decide η0
    fun i => ⟨(i.castAdd count).castAdd m, (i.natAdd count).castAdd m, fun _ _ => by simp only [Fin.append_left, Fin.append_right]; exact ratio i⟩
  refine ⟨Fin.append (Fin.append c (a * c)) 0, ?_, @last⟩
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  exact ⟨⟨first, second⟩, fun _ => ⟨⟨.inl ⟨0, map_zero _⟩, zero_mem _⟩, .of_fixed smul_zero⟩⟩
end

open GaussianFoundations.Galois Powers
variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {i : Op (Far.Const L) →ₒ Y.flat.C} {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : Powers.CoverField L} [Closed.IsCover F] (Φ : Floor H f home F) {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {inf : rows.Infinite} {K : (convex P₀).Convex}

set_option maxHeartbeats 800000 in
theorem Floor.exists_spanning (V : Piece (Φ.sites z count apart inf) Z ω o h n) (halves : HasHalves Φ.flowed Φ.B A) (big : A.model.IsBig K) (low : ∀ v, poles Φ.flowed v ∈ Deg K)
    (high : Limit.IsConvex (o - Φ.baseComparison₃.deg 1).1) (liftingCondition : IsFed M) :
    ∃ (Ω : Type) (_ : OpField Ω) (φ : Φ.U.F →ₒ Ω) (W : Yoneda.Plane _ φ Φ.baseComparison₃.reserved), Sites.IsSpanning (Φ.sites z count apart inf) W V.Q o := by
  have k := Φ.base.lowPencils Φ.U Φ.Λ low
  have base : 0 < A.model.vol ((Φ.base.baseComparison Φ.U Φ.Λ low).deg 1) := Φ.base.big
  obtain ⟨E, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 base) K)
  obtain ⟨flat⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := k.isLine flat big base tidy ((Yoneda.hasSectionRanks_sheaf _ (inv_pos.2 base) K).of_iso g a.iso) fun p => by
    rw [k.vol_eq rfl (Yoneda.hasSectionRanks_sheaf (f.under Y) one_pos K) p]; field_simp
  obtain ⟨R⟩ := line.nonempty_trivial (Φ.sites z count apart inf).order
  exact ⟨_, _, _, R.plane even, Φ.base.plane_hasPencils Φ.U Φ.Λ Φ.dom low halves R even, Φ.base.clears Φ.U Φ.Λ Φ.dom low, Φ.base.hasLegs Φ.U Φ.Λ Φ.dom,
    fun few l => by apply IsBase.lies_Φ <;> assumption, V.taut.thick, (liftingCondition.quot Z).multiple V.multiple V.taut.1, fun a => have := V.taut.space a; inferInstance, high⟩

end FormsAsCovers.Summit.Prime.Term
