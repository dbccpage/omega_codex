import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ModuleLowerBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.General
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanLower

noncomputable section
namespace FormsAsCovers.Blur.Image.Space₂
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open Gens (all)
variable {R : Type} [OpField R] {𝒮 : ℝ × ℝ → AddSubgroup R} {B : Space₂ 𝒮} {𝔞 𝔟 : Gens R}

theorem exists_countable (B : Space₂ 𝒮) (h : 𝔞 ⊆ all 𝒮) (D) : ∃ 𝔟 ⊆ 𝔞, 𝔟.Countable ∧ B.excess 𝔞 𝔟 D = 0 := by
  choose 𝔟 sub fin _ le using fun n : ℕ => B.exists_finite h D (δ := (n : ENNReal)⁻¹) (by simp)
  exact ⟨_, Set.iUnion_subset sub, Set.countable_iUnion (fin · |>.countable), nonpos_iff_eq_zero.1 <|
    ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => (B.excess_mono subset_rfl (Set.subset_iUnion 𝔟 n)).trans (le n)⟩

theorem Keeps.excess_eq {γ : R →+* R} (k : B.Keeps γ) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (D) : B.excess (Prod.map id γ '' 𝔞) (Prod.map id γ '' 𝔟) D = B.excess 𝔞 𝔟 D := by
  have this {𝔞 : Gens R} (a : 𝔞 ⊆ all 𝒮) : B.excess (Prod.map id γ '' 𝔞) ∅ D = B.excess 𝔞 ∅ D := by
    simpa only [excess, ideal, iSup_image, iSup_emptyset, iSup_subtype, Prod.map_fst, Prod.map_snd, id] using k.iSup D fun p : 𝔞 => a p.2
  have e := this (Set.union_subset b a)
  rw [Set.image_union, B.excess_union, B.excess_union, this b, Set.union_empty, Set.union_empty] at e
  exact (ENNReal.add_right_inj (B.len_ne_top (B.isSub_Γ.ideal_le b))).1 e

theorem _root_.FormsAsCovers.Blur.exists_like {ι κ : Type} [Countable ι] [Countable κ] (x : ι → R) (β : κ → R) (J) :
    ∃ γ₀ γ : 𝔖, (∀ i, γ • x i = Grand.Variety.ev (x i)) ∧ ∀ k, γ • move J (γ₀ • β k) = Grand.Variety.od (β k) := by
  obtain ⟨Z, c, l⟩ := exists_lies x
  obtain ⟨γ₀, off⟩ := Hall.exists_smul_off β (c.preimage J.injective)
  obtain ⟨g, a⟩ := exists_move_eq TestsBoundedBy.even x; obtain ⟨h, b⟩ := exists_move_eq TestsBoundedBy.odd β; obtain ⟨j, e⟩ := exists_move_eq J (γ₀ • β)
  replace b : (h * (j * γ₀)⁻¹) • move J (γ₀ • β) = move TestsBoundedBy.odd β := by simp [e, b, mul_smul]
  obtain ⟨γ, p, q⟩ := (l.apart (lies_move J off) (Set.disjoint_image_right.2 disjoint_compl_right)).exists_glue (g := g) (h := h * (j * γ₀)⁻¹) <| by
    rw [← a, b]; exact (lies_move _ (Nominal.lies x)).apart (lies_move _ (Nominal.lies β)) (by simpa using Grand.Variety.disjoint_halves)
  exact ⟨γ₀, γ, fun i => (congrFun (p.trans a.symm) i).trans (map_move _ (fun x : ι → R => x i) (fun _ _ => rfl) x), fun k => by
    simpa only [Grand.Variety.od, moveHom_apply, Pi.smul_apply, map_move _ (fun x : κ → R => x k) fun _ _ => rfl] using congrFun (q.trans b) k⟩

end FormsAsCovers.Blur.Image.Space₂

namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Gens (all)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ R ι : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ Λ c₁ c₂ c w t T : ℝ} [Sections R] [MulSemiringAction 𝔾 R] {Y : Geometry R} {y x : R →ₒ S.R}

variable (S) in
def Square.cokernelLength (y : Bool) (D : ι → ℝ × ℝ) (P : ι → S.R) (t T : ℝ) : ℝ := (S.G (S.Γ (bidegree y t T)) (S.space₂.odd D P (bidegree y t T))).toReal / (S.vol * t ^ S.d)

theorem Square.isMap (h : IsAlgebra S.sec) {D} {f : S.R} (m : f ∈ S.sec D) : (S.space₂.even h).IsMap (S.act (od f)) D :=
  ⟨fun s (ξ : S.Amb) => show od f • ev s • ξ = ev s • od f • ξ by simp only [← mul_smul, (commute_evenEmbedding_oddEmbedding s f).eq], fun D' =>
    (im_le (S := S) (h.move_mem _ m) (D' - D)).trans_eq (congrArg S.Γ (add_sub_cancel ..))⟩

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

theorem like (h : IsAlgebra S.sec) {ν E U δ ε l₀} {β : Fin ν → S.R} (mem : ∀ i, β i ∈ S.sec E) (near : ∀ i, S.Nearly (𝓒.box (𝓒.cell l₀) U) δ ε (β i)) :
    a.levels.Like (S.space₂.even h) (S.space₂.odd (fun _ => E) β) (𝓒.near S U δ ε E) ν 1 := fun g => (𝓒.conj (a.incl g⁻¹) l₀).mono fun l ⟨l', le, _, conj⟩ 𝔞 ma 𝔟 mb D => by
  obtain ⟨𝔞', sa, ca, za⟩ := S.space₂.exists_countable ma (D - E)
  obtain ⟨𝔟', sb, cb, zb⟩ := S.space₂.exists_countable mb D
  have := (ca.union cb).to_subtype
  obtain ⟨γ₀, γ, even, odd⟩ := exists_like (fun p : ↥(𝔞' ∪ 𝔟') => p.1.2) (a.act (g, g)⁻¹ <| β ·) (TestsBoundedBy.even.trans (TestsBoundedBy.odd.trans TestsBoundedBy.odd))
  let b : Gens S.R := .of E fun i => od (od (ev (γ₀ • a.act (g, g)⁻¹ (β i))))
  have sub : b ⊆ 𝓒.near S U δ ε E l := Set.range_subset_iff.2 fun i =>
    ⟨_, ⟨S.copy_mem _ (a.mem _ (mem i)), (a.box (g, g)⁻¹ (near i) fun k m => 𝓒.anti le ((conj k).2 m)).copy γ₀⟩, rfl⟩
  refine ⟨b, ⟨sub, (congrArg _ Set.image_univ.symm).trans_le ((Set.encard_image_le ..).trans (by simp))⟩, ?_⟩
  let φ : S.R →+* S.R := ev.comp (a.act (g, g)).toRingHom
  have keep : S.space₂.Keeps φ := (S.space₂.keeps_move h _).comp (a.respects _).keeps
  have move (s : S.R) : QuaternionForms.move γ.toEmbedding s = γ • s := QuaternionForms.move_eq _ (Nominal.lies s) fun _ _ => rfl
  have ideal (X 𝔞) : (a.levels.move (S.space₂.even h) g).ideal X 𝔞 D = S.space₂.ideal X (Prod.map id φ '' 𝔞) D :=
    (iSup_image (f := Prod.map id φ) (g := fun p : (ℝ × ℝ) × S.R => Submodule.map (S.act p.2) (X (D - p.1)))).symm
  refine le_of_eq_of_le (congrArg₂ (fun X Y : Submodule S.Λ S.Amb => S.G X Y) (ideal _ 𝔞) (ideal S.Γ 𝔟)) ?_
  rw [ENNReal.coe_one, one_mul]
  refine (S.G.triangle _ (S.space₂.ideal (S.space₂.odd (fun _ => E) β) (Prod.map id φ '' 𝔞') D) _).trans ((add_le_add (le_of_eq ?_) ?_).trans (zero_add _).le)
  · have this (𝔞) : S.space₂.ideal (S.space₂.odd (fun _ => E) β) (Prod.map id φ '' 𝔞) D = ⨆ i, (S.space₂.ideal S.Γ (Prod.map id φ '' 𝔞) (D - E)).map (S.act (od (β i))) := by
      simp only [Space₂.ideal, Space₂.odd, relations, Submodule.map_iSup, iSup_image, ← Submodule.map_comp, sub_right_comm D E, iSup_comm (ι := Fin ν)]
      refine biSup_congr fun p _ => iSup_congr fun i => ?_; congr 1; ext; simp [φ, ← mul_smul, (commute_evenEmbedding_oddEmbedding ..).eq]
    rw [this, this, S.G.iSup_eq_zero]
    exact fun i => nonpos_iff_eq_zero.1 ((S.G.anti_right (le_iSup _ i)).trans ((S.G.map_le ..).trans ((keep.excess_eq ma (sa.trans ma) _).trans za).le))
  refine le_trans ?_ <| (((a.respects (g, g)).keeps.comp (S.space₂.keeps_move h γ.toEmbedding)).excess_eq
    (Gens.mul_subset S.mul_mem ma (sub.trans ((a.isLocal_near ..).subset l))) (sb.trans mb) D).trans_le ((S.G.triangle ..).trans (add_le_of_nonpos_right zb.le))
  replace even (p) (m : p ∈ 𝔞' ∪ 𝔟') : a.act (g, g) (γ • p.2) = φ p.2 := by rw [even ⟨p, m⟩]; exact a.move ..
  refine S.G.mono ((S.space₂.ideal_mono_left (Z := S.space₂.ideal S.Γ (.of E (od <| β ·))) fun D => by rw [Space₂.ideal, Gens.of, iSup_range]; rfl).trans
    ((S.space₂.ideal_mul ..).ge.trans (S.space₂.ideal_mono ?_))) (S.space₂.ideal_mono (Set.image_subset_iff.2 fun p m => ⟨p, sb m, by simp [Prod.map, move, even p (.inr m)]⟩))
  rintro _ ⟨_, ⟨p, m, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  refine ⟨_, ⟨p, sa m, _, ⟨i, rfl⟩, rfl⟩, Prod.ext rfl ?_⟩
  have := odd i
  rw [← Grand.Variety.move_move', ← Grand.Variety.move_move'] at this
  change a.act (g, g) (QuaternionForms.move _ (p.2 * QuaternionForms.move _ (QuaternionForms.move _ (QuaternionForms.move _ _)))) = φ p.2 * od (β i)
  rw [move, smul_mul', map_mul, even p (.inl m), this, map_inv]
  exact congrArg _ ((a.move ..).trans (congrArg od ((a.act _).apply_symm_apply _)))

variable (Y y x C) in
structure IsProduct : Prop where
  right : a.levels.Side Y.toSpace x true
  left : a.levels.Side Y.toSpace y false
  image : HasImage S.space₂ Y.toSpace x
  swap : HasImage S.space₂.swap Y.toSpace y
  uniform : Y.Uniform 𝔾 C
  pos : 0 < C
  ample : Y.Ample

variable {a} (h : a.IsProduct C Y y x) [Finite ι]
include h

theorem IsProduct.comes (s : Bool) {b : ι → ℝ} {P : ι → R} (mem : ∀ i, P i ∈ Blur.sec R (b i)) (pt : 0 < t) (pT : 0 < T) {μ}
    (le : S.cokernelLength s (bidegree s 0 <| b ·) (cond s x y <| P ·) t T ≤ μ) : a.Comes s (S.space₂.even h.image.algebra) (S.space₂.odd (bidegree s 0 <| b ·) (cond s x y <| P ·)) 1 C t T μ := by
  have pC := h.pos; have pv := S.vol_pos; have pu := div_pos pT pC
  have len : S.G (S.Γ (bidegree s t (T / C))) ⊥ = .ofReal (S.vol * (t * (T / C)) ^ S.d) := by cases s; exacts [mul_comm _ t ▸ S.len_eq pu pt, S.len_eq pt pu]
  have pos := len.trans_ne (ENNReal.ofReal_pos.2 (by positivity)).ne'
  replace le := (ENNReal.ofReal_toReal (ne_top le_rfl)).ge.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).1 le))
  rw [show μ * (S.vol * t ^ S.d) = μ / (T / C) ^ S.d * (S.vol * (t * (T / C)) ^ S.d) by rw [mul_pow]; field_simp, ENNReal.ofReal_mul' (by positivity), ← len] at le
  cases s
  · exact ⟨h.left.isFree _ fun i => h.swap.snd_mem (mem i), by rintro _ _ _ w l rfl rfl; exact h.left.general_swap mem h.uniform pt pu pT (mul_div_cancel₀ _ pC.ne').le h.swap l pos le⟩
  · exact ⟨h.right.isFree _ fun i => h.image.snd_mem (mem i), by rintro _ _ _ w l rfl rfl; exact h.right.general mem h.uniform pt pu pT (mul_div_cancel₀ _ pC.ne').le h.image l pos le⟩

variable (𝓒 y x) in
def _root_.FormsAsCovers.Blur.Diagonal.Cells.Moves (b : ℝ) (P : R) (p : R → Prop) : Prop := ∀ t > 0, ∀ η > 0, ∃ ν, ∀ ε > 0, ∀ h : 𝓒.E, ∃ U ∈ 𝓝 h.1, ∃ δ > 0, ∃ l,
  ∃ q ∈ Blur.sec R b, p q ∧ ∃ σ : Fin ν → R, S.cokernelLength true (fun _ => (0, 2 * b)) (x <| σ ·) t (4 * b) ≤ η ∧
    ∀ i, σ i ∈ Blur.sec R (2 * b) ∧ ∃ f ∈ S.sec (b, b), S.Nearly (𝓒.box (𝓒.cell l) U) δ ε (y q * x (σ i) - x P * f)

variable [IsDirectedOrder ℒ] (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (pρ : 0 < ρ) (pκ : 0 < κ)
include pure small sharp pρ pκ

theorem IsProduct.upper (thin : S.HasThinLayers K (𝓒.set ⊥)) (dim : HasFiniteCoveringDim 𝓒.E) (pΛ : 0 < Λ) (loss : Loses S.d C Λ κ c₁ c₂) (p₁ : 0 ≤ c₁) (p₂ : 0 ≤ c₂) :
    ∀ᶠ b in atTop, ∀ P ∈ Blur.sec R b, ∀ {ι : Type} [Finite ι] {v : ι → ℝ} {Q : ι → R}, (∀ i, Q i ∈ Blur.sec R (v i)) → ∀ {μ₁ μ₂ : ℝ≥0},
      S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) ((Λ + 1) * b) (2 * b) ≤ μ₁ →
      𝓒.Moves y x b P (fun q => S.cokernelLength false (fun i : Option ι => (i.elim b v, 0)) (fun i => y (i.elim q Q)) (5 * b) (Λ * b) ≤ μ₂) → ∀ ε > 0, ∀ᶠ l in atTop,
        𝓒.index l * (S.space₂.even h.image.algebra).colen (S.space₂.odd (fun i : Option ι => i.elim (0, b) (v ·, 0)) fun i => i.elim (x P) (y <| Q ·))
          (S.rels (𝓒.set l)) ((Λ + 1) * b, 5 * b) ≤ .ofReal (ρ * (c₂ * μ₂ + c₁ * μ₁) + ε) := by
  filter_upwards [eventually_gt_atTop 0, a.upper pure small sharp thin dim pρ h.pos pΛ pκ loss p₁ p₂] with b pb upper P mP ι _ v Q mQ μ₁ μ₂ size moves
  refine upper (Space₂.isSub_relations _ (Option.rec (h.image.snd_mem mP) fun i => h.swap.snd_mem (mQ i))) ?_
    (h.comes true (fun _ : Unit => mP) (by positivity) (by positivity) size) fun η pη => (moves _ (mul_pos pΛ pb) η pη).imp fun ν moves ε pε g => ?_
  · exact fun D => iSup_le fun _ => le_iSup_of_le (α := Submodule S.Λ S.Amb) none le_rfl
  obtain ⟨U, nhds, δ, pδ, l, q, mq, size₂, σ, size₃, near⟩ := moves ε pε g
  choose mσ f mf near using near
  refine ⟨U, nhds, δ, pδ, _, _, _, ⟨_, isMap _ (h.swap.snd_mem mq), fun D => ?_, fun D => ?_⟩, h.comes false (Option.rec mq mQ) (by positivity) (by positivity) size₂,
    h.comes true mσ (by positivity) (by positivity) size₃, a.like _ (fun i => sub_mem (by simpa using S.mul_mem (h.swap.snd_mem mq) (h.image.snd_mem (mσ i)))
      (by simpa [two_mul] using S.mul_mem (h.image.snd_mem mP) (mf i))) near⟩
  · change relations S.Γ _ _ D ≤ relations S.Γ _ _ D ⊔ S.im _ _
    exact iSup_le (Option.rec le_sup_right fun i => le_sup_of_le_left (le_iSup_of_le (some i) le_rfl))
  · change (relations S.Γ (fun _ => (0, 2 * b)) (x <| σ ·) (D - (b, 0))).map (S.act _) ≤ relations S.Γ _ _ D ⊔ relations S.Γ _ _ D
    refine Submodule.map_le_iff_le_comap.2 (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun ξ m => Submodule.mem_sup.2
      ⟨_, Submodule.mem_iSup_of_mem none ⟨od (f i) • ξ, ?_, rfl⟩, _, Submodule.mem_iSup_of_mem i ⟨ξ, by simpa [sub_sub] using m, rfl⟩, by simp [sub_smul, mul_smul]⟩)
    exact (congrArg S.Γ (by ext <;> dsimp <;> ring)).le (S.smul_mem (move_mem' TestsBoundedBy.odd (mf i)) m)

end Cells.Action
end FormsAsCovers.Blur.Diagonal
