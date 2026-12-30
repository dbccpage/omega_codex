import Gln.GaussianModel.Foundations.Moduli.Regular.TwoLegs
import Gln.GaussianModel.Foundations.Moduli.Regular.Layers
import Gln.GaussianModel.Foundations.Moduli.Regular.Jumps
import Gln.GaussianModel.Foundations.Moduli.Regular.Packing

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Filter Topology Set MeasureTheory Rules GaussianFoundations.Flow GaussianFoundations.Cross

variable {L Ω : Lin} [World L] [Tensor Ω] {w w₀ ε η Δ : ℝ}

theorem exists_le_V_sub {Z : Flow} {C : Square L Z} [C.Wide] {ψ} (f : C.Fin ψ) (hη : 0 < η) (p : 0 ≤ Δ) (hε : 0 < ε) :
    ∃ w, ∀ a b, comass ψ + η ≤ b → w ≤ max a b → max (a - mass ψ) 0 * Δ - ε ≤ C.V ψ a (b + Δ) - C.V ψ a b := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε Δ
  obtain ⟨w, -, h⟩ := exists_gap_le f hδ hε; obtain ⟨w', -, h'⟩ := exists_gap_le f.adj hη hε
  refine ⟨max w w', fun a b l big => ?_⟩
  obtain low | high := le_total (a - mass ψ) δ
  · grw [max_le low hδ.le]; linarith [C.V_mono f.1 f.1 le_rfl (le_refl a) (le_add_of_nonneg_right (a := b) p)]
  have g : gap C ψ a b ≤ ε := (le_max_iff.1 big).elim (fun k => gap_adj f a b ▸ h' b (by simpa) a (le_of_max_le_right k))
    fun k => h a (by linarith) b (le_of_max_le_left k)
  rw [max_eq_left (by linarith)]; unfold gap at g
  linarith [f.le_V (w := a) (w' := b + Δ) (by linarith) (by linarith)]

variable [Sheaves L] [Places L] {c : SmoothCurve L} {G : Rules.Factor c.square} {x : c.Valued Ω} {ψ ψ' φ β β' : line → ℝ}

theorem leading_one (f : c.square.Fin ψ) (p : IsProfile φ) (b : IsProfile β) (b' : IsProfile β') (le : β ≤ β') (wide : comass ψ + mass β' < w₀)
    (hε : 0 < ε) : ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G w₁ w₂} {C : Ω.Sub Unit},
      c.IsRegular x → c.TwoLegs F G w₁ w₂ → w₀ ≤ w₂ → w ≤ max w₁ w₂ → On G.sitesᶜ C →
        F.width * (∫ ξ, (β' ξ - β ξ) * exc (x (F.K (φ + line.shift ξ ψ) ⊓ F.T w₁)) C) - ε ≤
          F.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ) ⊓ x (G.K β)) (C ⊔ x (G.K β')) := by
  have pos : 0 < ε / 5 := by positivity
  obtain ⟨η, hη, s₁⟩ := exists_pos_mul_lt pos (mass β' - mass β)
  obtain ⟨χ, within, near, -⟩ := f.1.exists_within hη
  obtain ⟨δ, hδ, triangle⟩ := Rules.Factor.leading c.square within.adj f.adj.1
  obtain ⟨ε', hε', s₂⟩ := exists_pos_mul_lt pos (mass φ + mass ψ)
  obtain ⟨n, H⟩ := exists_leading c.square b b' le hδ hε'
  obtain ⟨e, he, s₃⟩ := exists_pos_mul_lt pos (n + 1)
  obtain ⟨w, two⟩ := two_legs (mass φ + mass β') f he
  obtain ⟨w', V⟩ := exists_le_V_sub f (sub_pos.2 wide) (sub_nonneg.2 (mass_mono b b' le)) pos
  refine ⟨max w (w' + mass φ + mass β'), fun {Ω _ x F G w₁ w₂ C} r t l big o => ?_⟩
  rw [max_le_iff] at big
  have d := t.disjoint; have pF := F.width_pos; have pG := G.width_pos; have m := mass_nonneg p; have m' := mass_nonneg b'
  have q z := p.add (f.profile.shift z)
  have a χ : c.square.Alg (F.K χ ⊓ F.T w₁) := by member
  have aD χ : c.square.Alg (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂ ⊓ F.K φ ⊓ G.K χ) := by member
  have aT := x.le (F.const_T w₁)
  have ρ z : F.width * rk (F.K (φ + line.shift z ψ) ⊓ F.T w₁) = max (w₁ - mass φ - mass ψ) 0 := by
    rw [F.rk_K_T (q z) t.le_left, mass_add p (f.profile.shift z), mass_shift, sub_sub]
  replace two {χ} (q : IsProfile χ) (l : χ ≤ β') := two r t big.1 p q (by linarith) (by linarith [mass_mono q b' l])
  replace H := H x G (A := x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ)) (ρ := max (w₁ - mass φ - mass ψ) 0 / F.width) (η := η / F.width)
    (e := e / F.width) (M := (mass φ + mass ψ) / F.width) o (x.on aT (by member))
    (inf_le_of_left_le (x.mono (show c.square.Alg _ by member) aT (by order)))
    (x.continuous (fun _ => a _) ((c.continuous_K_add_shift F p f.profile).inf continuous_const))
    (fun z => by rw [x.rk_eq (a _), ← ρ z]; field_simp) (fun z => ?_) fun z α γ thin g l => ⟨_, x.on (a (φ + line.shift z χ)) (by member), ?_, ?_⟩
  · specialize V (w₁ - mass φ) (w₂ - mass β') (by linarith) (le_max_iff.2 ((le_max_iff.1 big.2).imp (by intro; linarith) (by intro; linarith)))
    rw [sub_add_sub_cancel, ← rk_D_K_K d f p b t.le_left t.le_right, ← rk_D_K_K d f p b' t.le_left t.le_right, ← x.rk_eq (aD β), ← x.rk_eq (aD β')] at V
    grw [x.inf_le (show c.square.Alg _ by member) (G.alg_K β), x.inf_le (show c.square.Alg _ by member) (F.alg_K φ)] at V
    specialize two b' le_rfl
    grw [← sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)] at two
    linear_combination F.width * H + V + two + 2 * s₁.le + s₂.le + s₃.le +
      ((max (w₁ - mass φ - mass ψ) 0 + 2 * η) * (mass β' - mass β) + n * e + (mass φ + mass ψ) * ε') * mul_inv_cancel₀ pF.ne'
  · grw [x.exc_point_le₂ aT (a _)]
    rw [le_div_iff₀' pF, excess_of_ge₂ inf_le_right, mul_sub, ρ, F.rk_T t.le_left]
    have := mass_nonneg f.profile
    exact sub_le_iff_le_add.2 (max_le (by linarith [le_max_left (w₁ - mass φ - mass ψ) 0]) (by positivity))
  · grw [x.exc_point_le₂ (a _) (a _), excess_inf_right_le, le_div_iff₀' pF, F.width_mul_excess_kernel_le (p.add (within.1.shift z)) (q z)]
    rw [sup_eq_right.2 (add_le_add le_rfl ((within.shift z).le (f.1.shift z))), mass_add p (f.profile.shift z), mass_add p (within.1.shift z),
      mass_shift, mass_shift]
    linarith
  · have i : G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂ ⊓ F.K φ ⊓ G.K γ ≤ G.K (γ + α) ⊔ F.K (φ + line.shift z χ) ⊓ F.T w₁ := by
      have := triangle d.symm thin g p
      rw [← Factor.symm d f.1, adj_adj] at this
      rw [sup_comm, inf_sup_indep F.indep F.indep]; order
    replace i := x.mono (aD γ) (Class.sup _ (G.alg_K _) (a _)) i
    rw [(SmoothCurve.map_sup_iff x (G.alg_K _) (a _)).2 (x.map_inf_of_indep (G.alg_K _) (a _) G.indep)] at i
    specialize two g ((le_add_of_nonneg_right thin.1.1).trans l)
    grw [i, mul_assoc, ← le_div_iff₀' pF] at two
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mass_nonneg thin.1)) two

theorem leading_Γ (r : c.IsRegular x) (g : c.IsLeg G) {B : L.Sub Unit} {C : Ω.Sub Unit} (a : c.Alg B) (k : Bdl B) (o : On G.sitesᶜ B)
    (b : IsProfile β) (b' : IsProfile β') (le : β ≤ β') (l : w ≤ G.width) (o' : On G.sitesᶜ C) :
    (∫ ξ, (β' ξ - β ξ) * exc (x (c.tr ξ B)) C) - h1 ⊥ B (w - mass β') ≤ G.width * exc (x (G.Γ B ⊓ G.T w) ⊓ x (G.K β)) (C ⊔ x (G.K β')) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (2 * (mass β' - mass β) + 1)
  obtain ⟨δ, hδ, thin⟩ := thin_layer_leg c.toCurve a k hη
  obtain ⟨n, H⟩ := exists_leading c.square b b' le hδ hη
  have off : G.Off B := ⟨c.reg_of_alg a, o⟩
  have e {φ} (p : IsProfile φ) : x (G.Γ B ⊓ G.T w) ⊓ x (G.K φ) = x (G.Γ B ⊓ G.K φ ⊓ G.T w) := by
    rw [map_Γ_K_T r g off p, x.map_inf (G.const_Γ B) (G.const_T w), inf_right_comm]
  have aΓ φ : c.square.Alg (G.Γ B ⊓ G.K φ ⊓ G.T w) := by member
  replace H := H x G (A := x (G.Γ B ⊓ G.T w)) (ρ := rk B) (η := η) (e := 0) (M := 1) o' (Class.top _) le_top
    (x.continuous (c.alg_tr · a) (c.continuous_tr B)) (fun z => (x.rk_eq (c.alg_tr z a)).trans (c.rk_tr ..))
    (fun _ => (excess_le_rk₂ ..).trans (rk_le_one _)) fun z α φ t p _ => ⟨_, x.on (c.alg_tr z a) (c.on_tr z o), (excess_self₃ _).trans_le hη.le, ?_⟩
  · have rank {φ} (p : IsProfile φ) : G.width * rk (x (G.Γ B ⊓ G.T w) ⊓ x (G.K φ)) = (w - mass φ) * rk B - ht B + h1 ⊥ B (w - mass φ) := by
      rw [e p, x.rk_eq (aΓ _), G.rk_Γ_K B p l, h0_eq]
    linear_combination H - rank b + rank b' + small.le + h1_nonneg (isSubbundlePair_bot k) (w - mass β)
  · have a' := c.alg_tr z a; have o' := c.on_tr z o
    refine le_trans (mul_le_mul_of_nonneg_left ?_ G.width_pos.le) ((thin G o t p).trans (add_zero _).ge)
    exact (excess_mono₃ (e p).le ((SmoothCurve.map_sup_iff x (G.alg_K _) a').2 (x.map_inf_of_indep (G.alg_K _) a' G.indep)).le).trans
      ((x.exc_point_le₂ (aΓ _) (Class.sup _ (G.alg_K _) a')).trans (excess_mono₃ inf_le_left le_rfl))

theorem leading_two (w₁ w₃ : ℝ) (f : c.square.Fin ψ) (f' : c.square.Fin ψ') (b : IsProfile β) (b' : IsProfile β') (le : β ≤ β') (hε : 0 < ε) :
    ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G H w₂} {C : Ω.Sub Unit},
      c.IsRegular x → c.TwoLegs F G w₁ w₂ → c.TwoLegs H G w₃ w₂ → Disjoint F.sites H.sites → w ≤ w₂ → On G.sitesᶜ C →
        F.width * H.width * (∫ ξ, (β' ξ - β ξ) * exc (x (F.K (line.shift ξ ψ) ⊓ F.T w₁) ⊓ x (H.K (line.shift ξ ψ') ⊓ H.T w₃)) C) - ε ≤
        F.width * H.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ G.Γ (H.K ψ') ⊓ F.T w₁ ⊓ H.T w₃ ⊓ G.T w₂) ⊓ x (G.K β)) (C ⊔ x (G.K β')) := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (max (w₁ - mass ψ) 0 + max (w₃ - mass ψ') 0)
  have k {ψ} (f : c.square.Fin ψ) w : ∃ v, ∀ F : Rules.Factor c.square, w ≤ F.width → F.width * h1 ⊥ (F.K ψ ⊓ F.T w) v ≤ η := by
    obtain m | m := le_or_gt w (mass ψ)
    · exact ⟨0, fun F l => by simp [F.K_inf_T_eq_bot f.profile l m, hη.le]⟩
    · exact ((tendsto_gap f m).eventually_le_const hη).exists.imp fun v h F l => (h1_K_T F f m l v).trans_le h
  obtain ⟨u, h₁⟩ := k f w₁; obtain ⟨v, h₃⟩ := k f' w₃
  refine ⟨u + v + mass β', fun {Ω _ x F G H w₂ C} r ⟨_, g, d₁, l₁, l₂⟩ ⟨_, _, d₃, l₃, _⟩ d big o => ?_⟩
  have a (F : Rules.Factor c.square) ψ w : c.square.Alg (F.K ψ ⊓ F.T w) := by member
  have i ψ ψ' : Indep (F.K ψ ⊓ F.T w₁) (H.K ψ' ⊓ H.T w₃) := F.indep
  have tr (F : Rules.Factor c.square) {ψ} (f : c.square.Fin ψ) w z : c.tr z (F.K ψ ⊓ F.T w) = F.K (line.shift z ψ) ⊓ F.T w := by
    rw [(c.tr z).map_inf (F.alg_K ψ) (c.alg_of_const (F.const_T w)), c.tr_const (F.const_T w), ← F.tr_K f.profile]; rfl
  have b₁ := (F.bundle_kernel_inf_truncation f l₁).1; have b₃ := (H.bundle_kernel_inf_truncation f' l₃).1; have both := Bdl.inf b₁ b₃
  have main := leading_Γ r g (Class.inf _ (a F ψ w₁) (a H ψ' w₃)) both (by member) b b' le l₂ o
  simp only [(c.tr _).map_inf (a F ψ w₁) (a H ψ' w₃), tr F f, tr H f', x.map_inf_of_indep (a F _ w₁) (a H _ w₃) (i ..)] at main
  rw [G.Γ_inf, G.Γ_inf, G.Γ_inf, G.Γ_eq (F.T w₁), G.Γ_eq (H.T w₃), inf_inf_inf_comm (G.Γ _), ← inf_assoc _ (F.T w₁) (H.T w₃)] at main
  have prod := Sheaf.H1_product_le (Sheaf.sheaf (F.K ψ ⊓ F.T w₁)) (Sheaf.sheaf (H.K ψ' ⊓ H.T w₃)) u v
  rw [← Sheaf.H1_smul, ← Sheaf.mul_def, Sheaf.mul_sheaf (Sheaf.apart_sheaf (i ..)), ← Sheaf.sheaf_inf b₁ b₃, Sheaf.H1_bot_sheaf both,
    Sheaf.H1_bot_sheaf b₁, Sheaf.H1_bot_sheaf b₃, Sheaf.sat_sheaf b₁, Sheaf.sat_sheaf b₃] at prod
  rw [← F.rk_K_T f.profile l₁, ← H.rk_K_T f'.profile l₃] at small
  have pos := (mul_pos F.width_pos H.width_pos).le
  linarith [mul_le_mul_of_nonneg_left main pos, mul_le_mul_of_nonneg_left ((h1_anti (isSubbundlePair_bot both) (le_sub_iff_add_le.2 big)).trans prod) pos,
    mul_le_mul_of_nonneg_left (h₁ F l₁) (mul_nonneg H.width_pos.le (rk_nonneg (H.K ψ' ⊓ H.T w₃))),
    mul_le_mul_of_nonneg_left (h₃ H l₃) (mul_nonneg F.width_pos.le (rk_nonneg (F.K ψ ⊓ F.T w₁)))]

end GaussianFoundations.Moduli.Regular
