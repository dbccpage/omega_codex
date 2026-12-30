import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FieldEmbedding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.GenericFibreSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Atlas

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Blur.True Filter Topology Model.Over
open Grand.Volume (ofMap)
open Grand.Variety (emb Consts late ev od tens excess ideal Serves map_ev map_oddEmbedding)
open Submodule (span)
open scoped Grand.Volume Pointwise

section
variable {P K F : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {distant : Bool} {Z : Widths X distant} [OpField K] [OpField F] [Consts K F] {f : F →ₒ X.self.Fn} {D : ℕ → P → ℝ} {ε δ : ℝ}

variable (Z K f) in
def Widths.Covers : Prop := ∀ c : K, ∀ η > 0, Z.Gen η 0 {f (emb K F c)}

theorem Widths.Covers.fraction (base : Z.Covers K f) {N A B : Set F} {σ y : F} {g : Laurent.Sym} (fin : N.Finite) (a : Z.Gen ε 0 (f '' A)) (b : Z.Gen ε D (f '' B))
    (m : σ ∈ span Kᵐᵒᵖ A) (unit : IsUnit σ) (small : ‖y‖ ≤ ε) (h : ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K y) (pos : 0 < ε) : Z.Gen (7 * ε) D (f '' N) := by
  have x := a.span f base (Set.finite_singleton σ) (y := 0) (δ := 2 * ε) (by simpa) (by simp; linarith)
  have y := Widths.Gen.span (ε := ε) (D := D) f base (A := (g • ·) '' B) (B := tens N {σ}) (δ := 3 * ε) (y := y) (by simpa only [Set.image_image, map_smul] using b.copy g)
    ((fin.image _).mul ((Set.finite_singleton σ).image _))
    (by rintro _ ⟨_, ⟨s, i, rfl⟩, _, ⟨_, rfl, rfl⟩, rfl⟩; exact h s i) (by linarith)
  rw [Set.image_singleton] at x
  refine (Widths.Gen.quotient (fin.image f) (y.subset ?_) x (unit.map f)).mono (by linarith)
  rintro _ ⟨_, ⟨_, ⟨s, i, rfl⟩, rfl⟩, _, ⟨_, rfl, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨s, i, rfl⟩, _, ⟨_, rfl, rfl⟩, rfl⟩, by simp⟩

variable (Z f) in
structure Widths.Holds (T : Tower K F late Unit e) (Q : ℕ → P → ℝ) : Prop where
  base : Z.Covers K f
  nonneg : 0 ≤ Q
  mono : Monotone Q
  le : Q ≤ Z.W
  scalars {a : ℚ} {c} : 0 < a → c ∈ T.scalars (fun _ => a) → ∀ᶠ j in atTop, f c ∈ X.self.secs ((a : ℝ) • Q j)
  pads : ∀ ε > 0, ∀ᶠ i in late, ∃ B, Z.Gen ε 0 (f '' B) ∧ ∀ t, ∃ C ⊆ T.scalars t, C.Finite ∧ T.pad t i ⊆ C * B

namespace Widths.Holds
variable {T : Tower K F late Unit e} {Q : ℕ → P → ℝ} (h : Z.Holds f T Q) {a : ℚ}
include h

theorem pad (p : 0 < a) (z : 0 < ε) : ∀ᶠ i in late, Z.Gen ε ((a : ℝ) • Q) (f '' T.pad (fun _ => a) i) := (h.pads ε z).mono fun i ⟨B, gen, k⟩ => by
  obtain ⟨C, sub, fin, le⟩ := k fun _ => a
  refine ⟨(T.finite ..).image _, (gen.2.and (fin.eventually_all.2 fun _ m => h.scalars p (sub m))).mono fun j ⟨⟨σ, m, y, x, w, k⟩, l⟩ => ⟨σ, m, y, x, w, ?_⟩⟩
  rintro _ ⟨_, i, rfl⟩
  obtain ⟨c, mc, b, mb, rfl⟩ := le i
  obtain ⟨s, ms, r, mr, e⟩ := Submodule.mem_sup.1 (k _ ⟨b, mb, rfl⟩)
  have comm := ((T.scalar (sub mc)).map f).commute
  obtain ⟨g, eq⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.even (f c)
  exact Submodule.mem_sup.2 ⟨_, mul_mem_sections_add (b := s) (l c mc) (by simpa using ms), f c * r, (comm r).eq ▸ Dvd.dvd.mul_right mr _,
    by rw [← mul_add, e, map_mul, map_mul, mul_assoc, show ev (f c) = f c from eq.trans (((T.scalar (sub mc)).map f).2 g)]⟩

theorem terms [Serves K F] {α : Type} {l : Filter α} {N : α → Set F} (fin : ∀ m, (N m).Finite) (mem : T.Terms l (fun _ => a) N) (pa : 0 ≤ a) (pos : 0 < δ) :
    ∀ᶠ m in l, Z.Gen δ ((a : ℝ) • Q) (f '' N m) := by
  obtain ⟨t, p, small⟩ := exists_pos_rat_lt (show 0 < δ / 14 by positivity)
  have z : (0 : ℝ) < t := by positivity
  have pt : Pos fun _ : Unit => t := fun _ => p
  obtain ⟨θ, pθ, frac⟩ := (exists_precision (K' := K) (F := F) (add_pos z z)).exists_gt
  let w := min 1 (T.v * monomial e fun _ : Unit => t)
  have pw : 0 < w := lt_min one_pos (mul_pos T.v_pos (pt.monomial e))
  refine (mem pt (show 0 < w * θ / 2 by positivity)).mono fun m near => ?_
  obtain ⟨i, near, rich, x, y⟩ := (near.and ((stable_lower (T.stable pt) pw inf_le_right (sub_lt_self 1 pθ)).and ((h.pad p z).and (h.pad (add_pos_of_nonneg_of_pos pa p) z)))).exists
  have κ : (0 : ℝ) < T.κ i := Nat.cast_pos.2 (T.κ_pos i)
  obtain ⟨σ, mσ, unit, g, r, small, k⟩ := frac (fin m) (T.finite _ i) (T.finite (fun _ => a + t) i) (mul_pos κ pw) ((Variety.excess_le_mul (one_le_inv₀ pw |>.2 inf_le_left)).trans_lt (by
    rw [mul_inv_cancel_right₀ pw.ne', inv_mul_lt_iff₀ pw]; exact near.trans_lt (half_lt_self (by positivity)))) rich
  have le (j) : (t : ℝ) • Q j ≤ (t : ℝ) • Z.W j := smul_le_smul_of_nonneg_left (h.le j) z.le
  refine (h.base.fraction (fin m) ?_ (y.absorb (D' := (a : ℝ) • Q) z.le fun j => by simpa [add_smul] using le j) mσ unit small k (add_pos z z)).mono (by linarith)
  simpa only [add_zero, Set.image_union] using (x.absorb (D' := 0) z.le fun j => by simpa using le j).union
    (Z.gen_of_eventually_mem_sections (D := 0) (Set.finite_one.image f) (Set.forall_mem_image.2 fun _ (e : _ = 1) => .of_forall fun _ => by simpa [e] using emb_const_mem_sections (Y := X.self) 1))
end Widths.Holds
end

variable {P P' : Type} {d : ℕ} [Meets d P] [Divisors P'] {W : Counted P} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓔 : Ground L n}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))}

theorem eventually_small {𝓕 : Factor} (h : W.Has 𝓕) {ι : Type} [Countable ι] (S : ι → Finset (Op 𝓕.F)) :
    ∀ᶠ A in W.models, ∀ X : A.Places P', ∀ ε > 0, ∃ δ > 0, ∀ i, IsSmall 𝓕 δ (S i) → X.model.IsSystem ε 0 (emb _ W.F '' (h.hom '' S i)) :=
  (W.eventually_narrows (Set.countable_range fun i => (0, ·) '' (h.hom '' S i))).mono fun A k X ε p => by
    obtain ⟨δ, z, k⟩ := (k 0).sections ((A.piece 0).chart.variety.eventually_span (X.model.sections_le_systems (n := 0) .zero (X.model.eventually_isSystem 0 p)))
    exact ⟨δ, z, fun i s => k _ ⟨i, rfl⟩ (Set.forall_mem_image.2 fun _ _ => zero_mem _) (Source.thinFor_zero (h.tiny z s)) 1 _ (((S i).finite_toSet.image _).image _)
      (by simpa only [one_smul, Set.image_id', Source.term_zero] using Submodule.subset_span)⟩

theorem eventually_quotient {ψ a} (m : W.monos.Mono ψ a) (unit : ∀ i, IsUnit (a i)) : ∀ᶠ A in W.models, ∀ (X : A.Places P') (Z : Widths X.model), ∀ ε > 0, ∀ᶠ i in late,
    ∃ q, Z.Gen ε 0 {q} ∧ X.model.self.embed (emb _ W.F (a i)) * q = X.model.self.embed (W.x ψ) := by
  filter_upwards [Counted.eventually_quot m, W.eventually_mem ψ] with A h mem X Z ε p
  obtain ⟨k, mem⟩ := mem.exists
  let Y := X.model.self
  have u (i) := (((W.x.val_isUnit (-ψ)).mul ((unit i).map (emb _ W.F))).map Y.embed)
  have near : Tendsto (fun i => (u i).unit.1) late (Y.nearby 0) := fun U i => ((h k mem).eventually
    (X.model.self_sections k 0 ▸ eventually_nearby (Y := Y) (n := k) .zero i)).mono fun _ h => h _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
  refine ((nearby_inv (b := fun i => ↑(u i).unit⁻¹) near (by simp only [Units.mul_inv, sub_self, norm_zero, tendsto_const_nhds])).eventually
    (nearby_cleared (Divisors.unit_mem (zero_mem _)) (Divisors.smul_mem p.le X.model.isConvex_first) ((X.model.isBig_first.smul p).3) p)).mono fun i h =>
    ⟨_, Z.of_cleared (Set.finite_singleton _) h, (Units.mul_inv_eq_iff_eq_mul _).2 ?_⟩
  rw [IsUnit.unit_spec, ← map_mul]; exact congrArg _ (by rw [← mul_assoc, ← AddChar.map_add_eq_mul]; simp)

set_option maxHeartbeats 800000 in
theorem eventually_pads {h : W.Has 𝓖.factor} {M : HodgeModel 𝓔 𝓖 𝔾 V stable A₀} {γ} (E : h.Embedding M γ) : ∀ᶠ A in W.models, ∀ (X : A.Places P') (Z : Widths X.model),
    letI f := X.model.self.embed.comp E.hom; Z.Covers (Op 𝓔.k.lin) f →
    ∀ ε > 0, ∀ᶠ i in late, ∃ B, Z.Gen ε 0 (f '' B) ∧ ∀ t, ∃ C ⊆ M.X.tower.scalars t, C.Finite ∧ M.X.tower.pad t i ⊆ C * B := by
  obtain ⟨R, 𝓢, dim, e, ι, H, eq, val, Θ, J, U, B, idx, -, -, -, -, -, scalars, pad, narrow, -⟩ := M.made
  have := M.countable
  have : Countable (V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap) := Function.Injective.countable (f := ι) fun a b k => Subtype.ext (Exponent.ext (by rw [← val, k, val]))
  let u := (𝓔.fibre 𝓖).units e
  have units (ψ) : W.monos.Mono (h.exp ψ.1) (h.hom <| u ψ ·) ∧ ∀ i, IsUnit (h.hom (u ψ i)) := by
    obtain rfl | ne := eq_or_ne ψ 0
    · simpa [u, Compositum.units] using! W.monos.one
    have : u ψ = fun i => ofMap (𝓖.u ψ.1 i).rep.1 := by
      simp only [u, Compositum.units, Function.update, ne, ↓reduceDIte, Function.comp_apply, Compositum.unit, 𝓔.word_eq, eq]; rfl
    exact this ▸ ⟨h.mono ψ.1, fun _ => ((Units.isUnit _).map ofMap).map h.hom⟩
  choose g narrow using fun m => skolem.1 (narrow m)
  choose t narrow using fun m => skolem.1 (narrow m)
  choose η pη frac using fun k : ℕ => exists_fraction (𝓔.fibre 𝓖) (Nat.one_div_pos_of_nat (n := k))
  choose! S small frac using frac
  let T (m i j) := (fun p => ev (u p.1 j) * od p.2) '' t m i
  filter_upwards [eventually_small (P' := P') h fun p : ℕ × ℕ × ℕ × ℕ => S p.1 (T p.2.1 p.2.2.1 p.2.2.2),
    eventually_countable_forall.2 fun ψ => eventually_quotient (P' := P') (units ψ).1 (units ψ).2] with A rows quot X Z base δ pos
  generalize hf : X.model.self.embed.comp E.hom = f at *
  obtain ⟨ε, p, rfl⟩ : ∃ ε > 0, 7 * ε + ε = δ := ⟨δ / 8, by positivity, by ring⟩
  obtain ⟨θ, pθ, rows⟩ := rows X ε p
  obtain ⟨k, lk⟩ := exists_nat_one_div_lt (lt_min pθ p)
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt (pη k)
  refine (narrow m).mono fun i ⟨fin, sub, tiny⟩ => ⟨B.base (idx i).2, ?_, fun a => ?_⟩; swap
  · by_cases z : Pos a
    · rw [scalars, pad]; exact (H.exists_pad B Θ z _).imp fun _ => .imp_right (.imp_right Eq.subset)
    · exact ⟨∅, by simp [M.X.tower.empty z]⟩
  have := fin.fintype
  obtain ⟨ρ, pρ, few⟩ := exists_pos_mul_lt p ((Fintype.card (t m i) + 1) * Fintype.card (t m i))
  obtain ⟨j, tiny, quot⟩ := (tiny.and (eventually_all.2 fun x : t m i => quot x.1.1 X Z ρ pρ)).exists
  choose q gen mul using quot
  replace tiny : (𝓔.fibre 𝓖).smallness.TinySet (η k) (T m i j) := tiny.mono lm.le
  obtain ⟨σ, mσ, unit, γ, y, ny, cleared⟩ := frac k _ tiny
  let f₀ := f.comp (emb (Op (Sht (matrices L) n)) M.X.F)
  have old (a) : f₀ a = X.model.self.embed (emb _ W.F (h.hom a)) := by rw [← E.hom_emb]; subst hf; rfl
  have row : Z.Gen ε 0 (f₀ '' ((𝓔.fibre 𝓖).op () '' S k (T m i j))) := by
    obtain ⟨a, b⟩ := rows (k, m, i, j) ((small k _ tiny).imp_right (.imp fun _ => .imp fun _ => .imp_right (·.trans (lk.le.trans inf_le_left))))
    convert Z.of_cleared (a.image _) b using 1
    simp only [Set.image_image, old]; exact Set.image_congr fun a _ => by rw [show (𝓔.fibre 𝓖).op () a = a from Op.graph_inj.1 (graph_ofFEmb ..)]
  have all := Widths.Covers.fraction (f := f₀) (fun c => by simpa only [f₀, OpHom.comp_apply, M.adjoins.tower] using base c) tiny.finite row row mσ unit
    (ny.trans (lk.le.trans inf_le_right)) cleared p
  obtain ⟨γ, moved⟩ := Variety.exists_move_on TestsBoundedBy.even (Set.countable_range q)
  replace all := (all.subset (N' := .range fun x : t m i => f₀ (ev (u x.1.1 j) * od x.1.2)) (Set.range_subset_iff.2 fun x => ⟨_, ⟨_, x.2, rfl⟩, rfl⟩)).mul_right
    (((Widths.Gen.range gen).copy γ).subset (N' := .range (ev <| q ·)) (Set.range_subset_iff.2 fun x => ⟨_, ⟨x, rfl⟩, (moved _ ⟨x, rfl⟩).symm⟩))
  obtain ⟨γ, odd⟩ := Variety.exists_move_on TestsBoundedBy.odd (((B.finite (idx i).2).image fun b => f (g m i • b)).countable)
  refine ((all.copy (γ * g m i)⁻¹).subset (Set.image_subset_iff.2 fun b mb => ?_)).mono (by linarith)
  obtain ⟨x, mx, e⟩ := sub ⟨b, mb, rfl⟩
  refine ⟨_, ⟨⟨x, mx⟩, rfl⟩, inv_smul_eq_iff.2 (.trans ?_ ((congrArg (od <| f ·) e).trans ((odd _ ⟨b, mb, rfl⟩).trans (by simp only [map_smul, mul_smul]))))⟩
  have new : f (M.x (ι x.1)) = X.model.self.embed (W.x (h.exp x.1.1)) := by rw [← E.exp_eq _ _ (val x.1), ← E.hom_x, ← hf]; rfl
  have fix (J) : QuaternionForms.move J (f (M.x (ι x.1))) = f (M.x (ι x.1)) := (QuaternionForms.exists_move_eq J _).elim fun s e => e.trans (((M.scalar _).map f).2 s)
  simp only [Pi.mul_apply, map_mul, map_ev, map_oddEmbedding]
  rw [(Variety.evenEmbedding_apart_oddEmbedding ..).commute.symm.right_comm, ← map_mul, old, mul ⟨x, mx⟩, ← new]
  exact congrArg (· * _) ((fix _).trans (fix _).symm)

end FormsAsCovers.Summit.Robustness.Bridge
