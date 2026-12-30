import Gln.GaussianModel.RankTwo.Planes.Words.Chains
import Gln.GaussianModel.RankTwo.Planes.Words.Constructions
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultraproduct
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.Foundations.Moduli.Invariant.Line

noncomputable section
namespace RankTwoForms.Planes.Letters.WordConstruction
open GaussianFoundations Maass WordFlags Lin.Sub Finset Filter Topology
open scoped BigOperators
variable {τ : Scale} {L K : Lin} [World L] [Tensor K] {W : AllFields τ L} {α I : Type} {s : Source L α} (F F' : WordConstruction W s) (𝒰 : Ultrafilter I)

instance (x : I → α) (t r) : HasLim (K := fun _ => L) fun i => (F.word (x i)).flag t r :=
  .of_on F.countable.1 fun _ => (Word.isShade _).mem t r

def steps (x : I → α) (t : F.T) (r : ℝ) : (FieldUltrapower 𝒰 L).Sub Unit := ulim 𝒰 fun i => (F.word (x i)).flag t r

theorem tendsto_mean {f : F.T → I → ℝ} {g : F.T → ℝ} (h : ∀ t, Tendsto (f t) 𝒰 (𝓝 (g t))) : Tendsto (𝔼 t, f t ·) 𝒰 (𝓝 (𝔼 t, g t)) := by
  simp only [Fintype.expect_eq_sum_div_card]; exact (tendsto_finsetSum _ fun t _ => h t).div_const _

theorem chain (x : I → α) (t) : Chain F.S (F.steps 𝒰 x t) where
  anti _ _ l := ultralimit_mono₄ (.of_forall fun i => ((F.word (x i)).flag t).antitone l)
  zero := by simp [steps, fun i => (Flag.lawSupportedIn_Icc_iff.1 ((F.word (x i)).isShade.lawSupportedIn₃ t)).1]
  on r := on_ultralimit (.of_forall fun i => (F.word (x i)).isShade.mem t r)

theorem tendsto_weight (x : I → α) (t) : Tendsto (fun i => ((F.word (x i)).flag t).mean) 𝒰 (𝓝 (weight (F.steps 𝒰 x t) ⊤)) := by
  have e (i) := Moduli.Invariants.integral_eq ((F.word (x i)).isShade.lawSupportedIn₃ t) ⊤
  have := (Prevaluation.tendsto_integral (u := fun i r => -rk ((F.word (x i)).flag t r)) (fun i _ _ l => neg_le_neg (rk_mono (Flag.antitone _ l)))
    fun r => (tendsto_rk_ultralimit 𝒰 fun i => (F.word (x i)).flag t r).neg).neg
  simp only [inf_top_eq, Flag.meanOn_top] at e
  simpa [weight, steps, e] using this

theorem chains (x : I → α) : Chains F.S F.mass (F.steps 𝒰 x) :=
  ⟨F.chain 𝒰 x, tendsto_nhds_unique (F.tendsto_mean 𝒰 (F.tendsto_weight 𝒰 x)) (by simp [fun i => (F.word (x i)).isShade.mean, F.rk_eq])⟩

variable {𝒰} {v : I → Tests L} (ℒ : ValuedLimit 𝒰 (fun _ => L) v) (p : Galois.Point (FieldUltrapower 𝒰 L) K)

theorem chains_at (x : I → α) : Chains F.S F.mass (p <| F.steps 𝒰 x · ·) := (F.chains 𝒰 x).map p.toSpec fun _ => p.on

def ratio (x : I → α) (E : F.T → K.Sub Unit) : ℝ := meanWeight₂ (p <| F.steps 𝒰 x · ·) E / F.mass

def share (x : I → α) (E : F.T → L.Sub Unit) : ℝ := F.ratio ℒ.redPoint x fun t => ℒ.redPoint (udiag 𝒰 L (E t))

theorem ratio_mem (x E) : F.ratio p x E ∈ Set.Icc 0 1 :=
  ((F.chains_at p x).flagWeight_mem_Icc E).imp (div_nonneg · F.mass_pos.le) (div_le_one F.mass_pos).2

theorem ratio_fixed {g : Equiv.Perm Site} (f : ∀ s ∈ F.S, g s = s) (x) (E : F.T → K.Sub Unit) : F.ratio p x (perm g <| E ·) = F.ratio p x E := by
  rw [ratio, (F.chains_at p x).flagWeight_perm_of_fixed f, ratio]

def Covers (E : F.T → L.Sub Unit) (X : Set (I → α)) (δ : ℝ) : Prop := ∃ M : F.T → (FieldUltrapower 𝒰 L).Sub Unit,
  (∀ t, ℒ.redPoint (M t) ≤ ℒ.redPoint (udiag 𝒰 L (E t))) ∧ ∀ x ∈ X, 1 - δ ≤ F.ratio (Galois.SitedFieldEmbedding.id _).toPoint x M

theorem covers {x E δ} (h : 1 - δ < F.share ℒ x E) : F.Covers ℒ E {x} δ := by
  choose M l w using fun t => ((F.chains 𝒰 x).chain t).exists_lift ℒ.redPoint.toSpec (fun l c d => by
    obtain ⟨N, a, b, rfl⟩ := ValuedField.exists_red_between (ℒ.point.mono l) c d
    obtain ⟨M, u, v, rfl⟩ := ℒ.exists_point_between l a b
    exact ⟨M, u, v, rfl⟩) (ℒ.redPoint (udiag 𝒰 L (E t))) (mul_pos (sub_pos.2 h) F.mass_pos)
  have := expect_le_expect (s := univ) fun t _ => w t
  rw [expect_add_distrib, Fintype.expect_const, sub_mul, share, ratio, div_mul_cancel₀ _ F.mass_pos.ne', meanWeight₂] at this
  exact ⟨M, l, forall_eq.2 ((le_div_iff₀ F.mass_pos).2 (show _ ≤ 𝔼 t, weight (F.steps 𝒰 x t) (M t) by linarith))⟩

theorem exists_product : ∃ G : WordConstruction W s, ∀ E E', ∃ A O, ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v),
    (∀ x, G.share ℒ x A = F.share ℒ x E * F'.share ℒ x E' ∧ G.share ℒ x O = F.share ℒ x E + F'.share ℒ x E' - F.share ℒ x E * F'.share ℒ x E') ∧
      ∀ {X X' δ}, F.Covers ℒ E X δ → F'.Covers ℒ E' X' δ → G.Covers ℒ O (X ∪ X') δ := by
  obtain ⟨G, e, g, d, m, l⟩ := F.exists_mul F'
  have key {I : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] (p : Galois.Point (FieldUltrapower 𝒰 L) K) (x) {U V} {E : F.T → K.Sub Unit} {E' : F'.T → _}
      (u : F.S ⊆ U) (v : g '' F'.S ⊆ V) (d : Disjoint U V) (o : ∀ t, On U (E t)) (o' : ∀ t, On V (E' t)) :
      let a := F.ratio p x E; let b := meanWeight₂ (perm g <| p <| F'.steps 𝒰 x · ·) E' / F'.mass
      G.ratio p x (fun t => E (e.symm t).1 ⊓ E' (e.symm t).2) = a * b ∧ G.ratio p x (fun t => E (e.symm t).1 ⊔ E' (e.symm t).2) = a + b - a * b := by
    have c := (F.chains 𝒰 x).subset u
    have c' := ((F'.chains 𝒰 x).map (perm g).toSpec fun _ => on_image_perm.2).subset (v.trans d.subset_compl_left)
    have := (c.map p.toSpec fun _ => p.on).flagWeight_inf_and_sup (c'.map p.toSpec fun _ => p.on) (m ▸ (G.chains_at p x).comp e)
      (fun t r a r' b => (p.map_inf_of_indep (On.indep_compl ((c.chain _).on r) ((c'.chain _).on r'))).ge.trans (p.mono (by
        simpa [steps] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun i => l (x i) t.1 t.2 r a r' b)))) o fun t => On.mono (o' t) d.subset_compl_left
    simp only [meanWeight_comp_equiv (β := (p <| G.steps 𝒰 x · ·)) e, Emb.toSpec_apply, p.map_perm] at this
    have a := F.mass_pos
    have b := F'.mass_pos
    simp only [ratio, this, m]; constructor <;> field_simp
  have fix {I : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] (p : Galois.Point (FieldUltrapower 𝒰 L) K) (x) {k : Equiv.Perm Site}
      (f : ∀ s ∈ F'.S, k s = g s) (E : F'.T → K.Sub Unit) : meanWeight₂ (perm g <| p <| F'.steps 𝒰 x · ·) (perm k <| E ·) / F'.mass = F'.ratio p x E := by
    rw [← F'.ratio_fixed p (g := g⁻¹ * k) (by simp +contextual [f]), ratio, ← flagWeight_perm (β := (p <| F'.steps 𝒰 x · ·)) g]; simp [perm_mul]
  refine ⟨G, fun E E' => ?_⟩
  obtain ⟨j, k, U, V, a, b, u, v, cu, cv, d, o, o'⟩ := exists_apart F.countable.1 (F'.countable.1.image g) d E (perm g <| E' ·)
  refine ⟨fun t => perm j (E (e.symm t).1) ⊓ perm k (perm g (E' (e.symm t).2)), fun t => perm j (E (e.symm t).1) ⊔ perm k (perm g (E' (e.symm t).2)),
    fun {I 𝒰 _} ℒ => ⟨fun x => ?_, fun ⟨M, m, h⟩ ⟨M', m', h'⟩ => ?_⟩⟩
  · have := key ℒ.redPoint x u v d (fun t => ℒ.redPoint.on ((udiag 𝒰 L).on (o t))) fun t => ℒ.redPoint.on ((udiag 𝒰 L).on (o' t))
    have i (t t') := On.indep ((udiag 𝒰 L).on (o t)) ((udiag 𝒰 L).on (o' t')) d
    simp only [share, Hom.map_inf, Hom.map_sup, ℒ.redPoint.map_inf_of_indep (i ..), ℒ.redPoint.map_sup_of_indep (i ..)]
    simpa only [Galois.SitedFieldEmbedding.map_perm, Galois.Point.map_perm, F.ratio_fixed _ a, ← perm_mul, fix _ x (k := k * g) fun s m => b _ ⟨s, m, rfl⟩] using this
  obtain ⟨j', k', U', V', a', b', u', v', -, -, d', n, n'⟩ := exists_apart cu cv d (perm j <| M ·) (perm k <| perm g <| M' ·)
  have r (x) := (key (Galois.SitedFieldEmbedding.id _).toPoint x (u.trans u') (v.trans v') d' n n').2
  refine ⟨_, fun t => ?_, fun x mem => le_of_le_of_eq ?_ (r x).symm⟩
  · rw [ℒ.redPoint.map_sup_of_indep (On.indep (n _) (n' _) d'), Hom.map_sup, ← On.fixed (o _) a', ← On.fixed (o' _) b']
    refine le_trans ?_ (ℒ.redPoint.sup_le ..)
    simp only [Galois.SitedFieldEmbedding.map_perm, Galois.Point.map_perm]; grw [m, m']
  rw [F.ratio_fixed _ fun s m => a' s (u m), F.ratio_fixed _ a]
  simp only [← perm_mul]
  rw [fix _ x fun s m => by simp [b _ ⟨s, m, rfl⟩, b' _ (v ⟨s, m, rfl⟩)]]
  obtain ⟨_, _⟩ := F.ratio_mem (Galois.SitedFieldEmbedding.id _).toPoint x M
  obtain ⟨_, _⟩ := F'.ratio_mem (Galois.SitedFieldEmbedding.id _).toPoint x M'
  rcases mem.imp (h x) (h' x) with _ | _ <;> nlinarith

theorem exists_blocks (n : ℕ) : ∃ G : WordConstruction W s, ∀ E, ∃ O, ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v),
    (∀ x, G.share ℒ x O ≤ n * F.share ℒ x E) ∧ ∀ (x : Fin n → I → α) δ, (∀ j, 1 - δ < F.share ℒ (x j) E) → G.Covers ℒ O (.range x) δ := by
  induction n with
  | zero => exact ⟨F, fun _ => ⟨⊥, fun _ => ⟨by simp [share, ratio, meanWeight₂], fun _ _ _ => ⟨⊥, by simp⟩⟩⟩⟩
  | succ n ih =>
    choose G O h using ih
    choose G' _ O' k using F.exists_product G
    refine ⟨G', fun E => ⟨O' E (O E), fun ℒ => ⟨fun x => ?_, fun x δ l => ?_⟩⟩⟩
    · have : 0 ≤ F.share ℒ x E * G.share ℒ x (O E) := mul_nonneg (ratio_mem ..).1 (ratio_mem ..).1
      rw [((k E _ ℒ).1 x).2]; push_cast; linarith [(h E ℒ).1 x]
    · rw [Fin.range_fin_succ]; exact (k E _ ℒ).2 (F.covers ℒ (l 0)) ((h E ℒ).2 _ δ fun _ => l _)

theorem exists_symmetric (H : Type) [Fintype H] [Nonempty H] : ∃ G : WordConstruction W (s.families H), ∀ E, ∃ O,
    ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v) (x : I → H → α),
      (∀ σ, 1 - F.share ℒ (x · σ) E ≤ Fintype.card H * (1 - G.share ℒ x O)) ∧
        ∀ ε ∈ Set.Ioc 0 1, F.Covers ℒ E (.range fun σ => (x · σ)) (ε ^ 2) → 1 - G.share ℒ x O ≤ (1 + Fintype.card H) * ε := by
  obtain ⟨G, e, m, h⟩ := F.exists_mean H
  have pos := F.mass_pos
  refine ⟨G, fun E => ⟨(E <| e.symm ·), fun {I 𝒰 _} ℒ x => ?_⟩⟩
  have c := m ▸ (G.chains 𝒰 x).comp e
  simp only [share, ratio, m, ← meanWeight_comp_equiv e fun t => ℒ.redPoint (udiag 𝒰 L (E t)), one_sub_div pos.ne', ← mul_div_assoc, div_le_div_iff_of_pos_right pos]
  refine ⟨fun σ => (inv_mul_le_iff₀ (by positivity)).1 ?_, fun ε p ⟨M, l, k⟩ => ?_⟩
  · exact (F.chains_at _ _).le_mean (c.map ℒ.redPoint.toSpec fun _ => ℒ.redPoint.on) ⟨by positivity, Nat.cast_inv_le_one _⟩ fun t r p =>
      ℒ.redPoint.mono (ultralimit_mono₄ (.of_forall fun i => by simpa using (h (x i) ((Fintype.card H : ℝ)⁻¹ * r) (by positivity)).1 σ t))
  have a := c.mean_le (E := M) (fun σ => F.chains 𝒰 (x · σ)) ⟨p.1.le, p.2⟩ fun r q => by
    simpa [steps] using le_of_tendsto_of_tendsto' (F.tendsto_mean 𝒰 fun t => tendsto_exc_ultralimit 𝒰 (fun i => (G.word (x i)).flag (e t) r)
      fun i => univ.sup fun σ => (F.word (x i σ)).flag t (ε * r))
      ((F.tendsto_mean 𝒰 fun t => tendsto_rk_ultralimit 𝒰 fun i => (G.word (x i)).flag (e t) r).const_mul ε) fun i => (h (x i) r q).2 ε p.1
  have b (σ) : F.mass - meanWeight₂ (F.steps 𝒰 (x · σ)) M ≤ ε ^ 2 * F.mass := by
    have : _ ≤ meanWeight₂ (F.steps 𝒰 (x · σ)) M := (le_div_iff₀ pos).1 (k _ ⟨σ, rfl⟩)
    linarith
  grw [sum_le_sum fun σ _ => b σ, sum_const, nsmul_eq_mul, card_univ] at a
  grw [div_le_iff₀ pos, ← c.meanWeight_le_meanWeight_point _ l]; exact le_of_mul_le_mul_left (by linarith) p.1

end RankTwoForms.Planes.Letters.WordConstruction
