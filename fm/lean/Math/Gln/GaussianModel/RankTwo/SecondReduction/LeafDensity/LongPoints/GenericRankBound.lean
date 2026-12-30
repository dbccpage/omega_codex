import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.SmallExcess
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.Excess
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.ApproximateConstancy
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopesAndCrossings

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Line Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {ξ δ : ℝ} {s w : Leg} {Y : Coordinate W} {m : α → Member} {g : G}

theorem Null.small_lower {e} (h : Null e) (k : ℕ) (d : 0 < δ) : Small δ fun g => e (g * slide (k : Adele)) :=
  ⟨h.1.comp (measurable_mul_const _), .of_mem fun _ => h.mem _, fun _ => (h.mem _).1, by simpa only [map_natCast] using (h.tendsto k).eventually_le_const d⟩

theorem Null.small {e} (h : Null e) (d : 0 < δ) : Small δ e := by simpa using h.small_lower 0 d

open Finset in
private theorem slopes_prob_le (p : RayPrime) {c : ℕ → Qbar} (h : Set.InjOn c (.Iio (p.1 ^ p.1))) (T : Finset Qbar) : (slopes p).prob {x | c x ∈ T} ≤ #T / (p : ℕ) ^ 2 := by
  classical
  have := p.2.pos
  rw [Points.slopes, Weight.prob_map, Weight.uniform, Set.preimage_ofPred_eq, Weight.prob_ofFinset, sum_const, nsmul_eq_mul, Fintype.card_fin, ← div_eq_mul_inv]
  gcongr ?_ / ?_
  · exact Nat.cast_le.2 (card_le_card_of_injOn (c ·.1) (fun _ m => (mem_filter.1 m).2) fun i _ j _ e => Fin.ext (h i.2 j.2 e))
  · exact_mod_cast Nat.pow_le_pow_right p.2.pos p.2.two_le

theorem limitEx_le_basis (Y : Rules W) (l : (w : ℝ) ≤ s) (B γ) : limitEx Y ⟨B, s, w, 0⟩ ≤ Y.ex ⟨B * ofInt γ, s, w, 0⟩ := by
  have h γ n := (limitEx_le ..).trans (Y.ex_eq (Near.rational (B := B) (γ := γ) l n)).ge
  refine (ne_or_eq (γ 1 1) 0).elim (h γ) fun z => (ge_of_tendsto (tendsto_limitEx Y (B * ofInt γ) 0 l) ?_).trans (limitEx_le ..)
  filter_upwards [eventually_ne_atTop 0] with ζ n
  refine (h (γ * .upper (ζ : FldInt)) ?_).trans_eq (Y.ex_eq (by simpa [mul_assoc] using Near.upper_nat (B := B * ofInt γ) (α := 0) l ζ))
  have := γ.det_eq ▸ γ.det_ne_zero
  simp [Matrix.mul_apply, z, n]; grind

theorem exists_primitive (p : RayPrime) [p.Principal] (n : FldInt) :
    ∃ γ : IntMat, γ 1 1 ≠ 0 ∧ intEmb p.gen / (intEmb auxMu * intEmb n) = intEmb (γ 0 1) / intEmb (γ 1 1) := by
  have key {b d} (z : d ≠ 0) : IsCoprime b (auxMu * d) → ∃ γ : IntMat, γ 1 1 ≠ 0 ∧ intEmb b / (intEmb auxMu * intEmb d) = intEmb (γ 0 1) / intEmb (γ 1 1) :=
    fun ⟨x, y, e⟩ => by
      have k : IntMat.fricke.det = auxMu := by simp [IntMat.det]
      obtain ⟨γ, m, -⟩ := IntMat.fricke.exists_like (a := auxMu * y) (b := b) (d := auxMu * d) (by linear_combination auxMu * e - k) (by simp [k]) (dvd_mul_right _ (-x)) (by simp [k])
      exact ⟨γ, by simp [m, z]⟩
  obtain rfl | z := eq_or_ne n 0
  · exact ⟨1, by simp⟩
  by_cases d : p.gen ∣ n
  · obtain ⟨u, rfl⟩ := d
    simpa [mul_left_comm _ (intEmb p.gen), div_mul_cancel_left₀ (intEmb_ne p.gen_ne_zero)] using key (right_ne_zero_of_mul z) isCoprime_one_left
  exact key z (by simpa [p.isCoprime_gen_iff, p.mem_ideal, ← p.residue_eq_zero] using d)

variable [Sheaves L] [Places L] {F : Far W} [F.Principal]

theorem eventually_ex_dir (h : ∀ a, excess Y (m a) g < ξ) : ∀ᶠ i in F.𝒰, ∀ a, Y.ex ((m a).problem (.ofPoint (g * fricke) (F.p i).leg 1)) < ξ :=
  eventually_all.2 fun a => (tendsto_leg.comp F.tendsto_primes).eventually ((tendsto_excess Y _ g).eventually_lt_const (h a))

theorem mild_dir (h : ∀ a, excess Y (m a) g < ξ) : Mild F Y.toRules m ξ (F.dir g 0) :=
  (eventually_ex_dir h).mono fun i h => ⟨⟨1, by simp [Far.dir]⟩, fun a => by simpa [Far.dir, Points.far, Problem.ofPoint] using (h a).le⟩

theorem mild_cross (h : ∀ a, excess Y (m a) g < ξ) (n : coord g 1 1 ≠ 0) :
    ∀ᶠ x in F.slope.ae, Mild F Y.toRules m ξ (cross (basis g) (.ofRat (rowOf g)) (.ofNat x)) := by
  obtain ⟨η, l, h⟩ := (eventually_all.2 fun a => eventually_gt_nhds (h a)).exists_lt
  let y i := (residue (F.p i) (datum.emb (rowOf g))).val
  let B i := basis g * ofInt (.upper (y i : FldInt) * .fricke) * dil (F.p i).leg⁻¹
  let z i (x : ℕ) : Qbar := intEmb (F.p i).gen / (intEmb auxMu * (y i - x))
  suffices ∀ a, ∀ᶠ x in F.slope.ae, ∀ᶠ i in F.𝒰, Y.ex ((m a).problem ⟨B i, (F.p i).leg, 1, z i (x i)⟩) ≤ ξ from
    (eventually_all.2 this).mono fun x h => (eventually_all.2 h).mono fun i h =>
      ⟨by simpa only [map_sub, map_natCast] using! exists_primitive (F.p i) (y i - x i), by rwa [far_eq]⟩
  refine fun a => (Weight.ae_ulim_iff_tendsto_prob_zero _ (p := fun i x => Y.ex ((m a).problem ⟨B i, (F.p i).leg, 1, z i x⟩) ≤ ξ)).2 <|
    squeeze_zero' (by simp) ?_ (F.tendsto_q.const_div_atTop (4 * Y.C ^ 2 * ((m a).scale 0 / (m a).scale 1 / (ξ - η) ^ 2)))
  filter_upwards [eventually_ex_dir h, (tendsto_leg.comp F.tendsto_primes).eventually (eventually_fits (m a)), eventually_residue_ne F n] with i h f u
  have p := (F.p i).2.pos
  have : NeZero (F.p i : ℕ) := ⟨p.ne'⟩
  let A j k := intEmb (coord g j k)
  obtain ⟨x, d⟩ := (Set.toFinite {(y i : Qbar), A 0 1 / A 1 1}).exists_notMem
  have c : A 1 1 ≠ 0 := by simpa [A, intEmb] using n
  have c : A 1 1 * x - A 0 1 ≠ 0 := by grind
  obtain ⟨γ, e, -⟩ := (meets_long (k := (A 0 0 - A 1 0 * x) / (A 1 1 * x - A 0 1) / intEmb auxMu) (x := x) u (by grind [intEmb_ne auxMu_ne_zero])).equivalent
    (by simpa only [y, ZMod.natCast_zmod_val] using meets_slopes (F.p i) (basis g) (y := y i) (x := x) (by grind))
  have e : B i * ofInt γ = g * fricke * dil (F.p i).leg⁻¹ := e.symm
  have k := limitEx_le_basis Y.toRules (s := (m a).leg 0 * (F.p i).leg) (w := (m a).leg 1 * 1) (by simpa only [Leg.coe_mul] using! f.ordered) ((m a).g * B i) γ
  rw [mul_assoc (m a).g, e, ← one_div] at k
  obtain ⟨Z, c, r⟩ := exists_ex_le Y.toRules f (B i) (sub_pos.2 l)
  refine le_trans (Weight.prob_mono _ fun x b => not_not.1 fun o => b ((r _ o).trans (le_sub_iff_add_le.1 (by rw [sub_sub_cancel]; exact k.trans (by simpa [Problem.ofPoint, Member.problem] using (h a).le)))))
    ((slopes_prob_le _ (c := z i) (fun x _ x' _ e => by simpa [z, div_eq_mul_inv, intEmb] using e) Z).trans ?_)
  grw [c]; exact le_of_eq (by rw [Function.comp_apply, RayPrime.coe_leg, F.coe_q]; field_simp)

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {p : α → Equiv.Perm Site}

variable (Y f p m) in
def Below (ε : ℝ) (z : F.Pt) : Prop :=
  ∀ C, S.const C → exc (f (S.const.toLin C)) (plain F Y.toRules p m z) ≤ exc C (Finset.univ.sup fun a => perm (p a) (S.member (m a))) + ε

theorem Below.mono {z} (h : Below Y m f p δ z) (l : δ ≤ ξ) : Below Y m f p ξ z := fun C c => (h C c).trans (by gcongr)

variable (E : F.Embeds R f) (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m)
include E d

theorem exists_below (e : 0 < δ) : ∃ ξ > 0, ∀ z, Mild F Y.toRules m ξ z → Below Y m f p δ z := by
  have r {K : Lin} [Tensor K] {A : Member → K.Sub Unit} (o : ∀ m, On Y.sites (A m)) (r : ∀ m, rk (A m) = 1 / 2) (T : Finset α) :
      rk (T.sup fun a => perm (p a) (A (m a))) = 1 - (1 / 2) ^ T.card := by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T n ih =>
      have i : Indep (perm (p a) (A (m a))) (T.sup fun a => perm (p a) (A (m a))) :=
        ⟨_, On.image (o _) _, Class.finsetSup _ fun b k => On.mono (On.image (o _) _) (d (ne_of_mem_of_not_mem k n)).subset_compl_right⟩
      rw [Finset.sup_cons, i.rk_sup, ih]; simp [r]; ring
  refine (rk_sup_le E p m e).imp fun ξ h => ⟨h.1, fun z mild C c => ?_⟩
  rw [exc, exc, plain, r (A := F.value _ z) (F.on_member _ _) (F.rk_member _ _), r (A := S.member) (R.sites_eq ▸ S.on_member) fun _ => S.rk_member, sup_comm, sup_comm C]
  linarith [h.2 z mild C c]

theorem exists_long : ∃ e, Null e ∧ ∀ g, Below Y m f p (e g) (F.dir g 0) ∧ ∀ ε > e g, (∀ θ : Adele, ∀ᶠ k in atTop, Below Y m f p ε (F.fixed (g * slide θ) k)) ∧
    (coord g 1 1 ≠ 0 → ∀ᶠ x in F.slope.ae, Below Y m f p ε (cross (basis g) (.ofRat (rowOf g)) (.ofNat x))) := by
  have top z : Below Y m f p 1 z := fun C _ => le_add_of_nonneg_of_le (exc_nonneg ..) ((excess_le_rk₂ ..).trans (by simpa using rk_le_card (f (S.const.toLin C))))
  obtain ⟨e, n, h⟩ := exists_null (P := fun g ε => Below Y m f p ε (F.dir g 0) ∧ (∀ θ : Adele, ∀ᶠ k in atTop, Below Y m f p ε (F.fixed (g * slide θ) k)) ∧
    (coord g 1 1 ≠ 0 → ∀ᶠ x in F.slope.ae, Below Y m f p ε (cross (basis g) (.ofRat (rowOf g)) (.ofNat x))))
    (fun g _ _ l h => ⟨h.1.mono l, fun θ => (h.2.1 θ).mono fun _ h => h.mono l, fun n => (h.2.2 n).mono fun _ h => h.mono l⟩) (by simp [top]) fun ε e => by
      obtain ⟨ξ, o, h⟩ := exists_below m E d e
      filter_upwards [eventually_all.2 fun a => longPoints_excess Y (m a) o] with g x
      refine ⟨h _ (mild_dir x), fun θ => ?_, fun n => (mild_cross x n).mono fun _ => h _⟩
      filter_upwards [((tendsto_const_add_cobounded θ).comp (tendsto_norm_atTop_iff_cobounded.1 (tendsto_natCast_atTop_atTop.congr fun k => (Adele.norm_natCast k).symm))).eventually (eventually_all.2 fun a => eventually_excess_lower Y (x a))] with k x
      have := h (F.fixed _ 0) (by simpa [Far.fixed] using! mild_dir x)
      simpa [Below, plain, value_fixed, slide_add, mul_assoc] using this
  refine ⟨e, n, fun g => ⟨fun C c => le_of_forall_pos_le_add fun ε o => ?_, fun ε l => (h g ε l).2⟩⟩
  exact add_assoc _ _ ε ▸ (h g _ (lt_add_of_pos_right _ o)).1 C c

theorem exists_cross (o : 0 < δ) : ∃ e, Small δ e ∧ ∀ g, coord g 1 1 ≠ 0 → ∀ C, S.const C → (F.slope fun x =>
    (exc (f (S.const.toLin C)) (plain F Y.toRules p m (cross (basis g) (.ofRat (rowOf g)) (.ofNat x))) -
      exc C (Finset.univ.sup fun a => perm (p a) (S.member (m a))))⁺) ≤ e g := by
  obtain ⟨e, n, h⟩ := exists_long m E d
  refine ⟨e, n.small o, fun g k C c => le_of_forall_gt_imp_ge_of_dense fun ε l => ?_⟩
  refine (F.slope.mono_ae (g := fun _ => ε) ((((h g).2 ε l).2 k).mono fun x h => ?_)).trans (by simp)
  exact sup_le (sub_le_iff_le_add'.2 (h C c)) ((n.mem g).1.trans l.le)

end RankTwoForms.Integers.Dense
