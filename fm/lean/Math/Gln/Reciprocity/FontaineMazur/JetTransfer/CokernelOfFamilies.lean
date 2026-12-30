import Gln.Reciprocity.FontaineMazur.JetTransfer.ContactOrder

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

open MeasureTheory

inductive Factor | jets (b : Bool) | coeff | mark
  deriving DecidableEq, Fintype

section
variable (G) (b : Bool)

def onJets : Embedding G.toBundle G.toBundle := G.copy (Factor.jets b)

def withCoeff : Embedding G.toBundle G.toBundle := G.copy₂ (i := Factor.jets b) (j := .coeff) (by simp)

def withMark : Embedding G.toBundle G.toBundle := G.copy₂ (i := Factor.jets b) (j := .mark) (by simp)

structure Reads (τ : Tensor G.toBundle G.toBundle G.toBundle) (e f : Embedding G.toBundle G.toBundle) : Prop where
  left : ∀ S, τ.left S = e.sub S
  right : ∀ S, τ.right S = f.sub S
  red : ∀ {δ} (h : 0 < δ) B, τ.redRight h B = f.red h B

variable {G}

theorem exists_reads (s : Set Factor) {e f : Embedding G.toBundle G.toBundle} (he : G.EmbOn s e) (hf : G.EmbOn sᶜ f) :
    ∃ τ, Reads G τ e f := ⟨he.tensor hf, by simp, by simp, fun _ _ => Bundle.Red.ext (by simp)⟩

theorem exists_reads_jets : ∃ τ, Reads G τ (onJets G !b) (withCoeff G b) :=
  exists_reads {.jets !b} (Ground.embOn_copy _ rfl) (Ground.embOn_copy₂ _ _ (by simp) (by simp))

variable (X : G.Sub)

@[simp] theorem withCoeff_left : (withCoeff G b).sub (G.tensor.left X) = (onJets G b).sub X := G.copy₂_left ..

@[simp] theorem withMark_left : (withMark G b).sub (G.tensor.left X) = (onJets G b).sub X := G.copy₂_left ..

@[simp] theorem withCoeff_right : (withCoeff G b).sub (G.tensor.right X) = (G.copy Factor.coeff).sub X := G.copy₂_right ..

@[simp] theorem withMark_right : (withMark G b).sub (G.tensor.right X) = (G.copy Factor.mark).sub X := G.copy₂_right ..

end

variable [Fintype T] {a ε : ℝ} {u : Bool → ℝ} {J : Bool → T → ℝ → G.Sub} {Γ A : Bool → G.Sub} {γ : T} {m : RealFiltration G.Sub}

theorem exists_chain (hJ : ∀ b, IsJets a (u b) (J b)) (h : ∀ b, Follows a (u b) ε (J b γ) (Γ b) (A b) m) {r : ℝ≥0} (pos : 0 < r)
    (le : 2 * r ≤ a) : ∃ K : ℝ → G.Sub, Antitone K ∧ ∀ s, G.IsSupportedOnFactors {Factor.mark}ᶜ (K s) ∧
      (∀ b, (withCoeff G b).sub (Γ b) ≤ K s ∧ (onJets G b).sub (J b γ s) ≤ K s) ∧
      (0 ≤ s → s ≤ a → u false * u true *
        (s * (weight m (A false) + weight m (A true) - m.mean - 3 * (‖m‖ ^ 2 / (2 * r)) - 2 * ε) - 4 * r ^ 2) ≤ 1 - val (K s)) := by
  have r0 := r.coe_nonneg
  have ha : 0 ≤ a := by linarith
  have hu (b) := (hJ b).pos
  have bounded := m.isBounded_truncate r
  have near := sub_le_weights_truncate m (A false) (A true) pos
  replace h (b) := h b r
  generalize m.truncate r = x at *
  choose τ hτ using exists_reads_jets (G := G)
  let X (b t) := G.tensor.along x fun c => J b γ (t - c)
  have anti (b) : Antitone (X b) := fun _ _ h => Tensor.along_mono _ _ fun _ => (hJ b).antitone γ (by linarith)
  have mono (b) (s : ℝ) : Monotone fun j => X b (s - r - j) := fun _ _ h => anti b (by linarith)
  let Z (s : ℝ) := ⨆ j, (τ false).left (J true γ j) ⊓ (τ false).right (X false (s - r - j))
  have term (s i j c : ℝ) (e : i + j + c = s - r) :
      (onJets G true).sub (J true γ j) ⊓ ((onJets G false).sub (J false γ i) ⊓ (G.copy Factor.coeff).sub (x.step c)) ≤ Z s := by
    refine le_iSup_of_le j (le_trans ?_ (inf_le_inf_left _ ((τ false).right_mono (G.tensor.le_along x _ c))))
    simp [(hτ _).left, (hτ _).right, show s - r - j - c = i by linarith, -le_inf_iff]
  have inside (b) (s j : ℝ) : (τ b).left (J (!b) γ j) ⊓ (τ b).right (X b (s - r - j)) ≤ Z s := by
    cases b
    · exact le_iSup_of_le j le_rfl
    refine (Tensor.left_inf_right_iSup ..).trans_le (iSup_le fun c => le_of_eq_of_le ?_ (term s j (s - r - j - c) c (by ring)))
    simp [(hτ _).left, (hτ _).right, inf_left_comm]
  have last (b s) : (onJets G b).sub (J b γ s) ≤ Z s := by
    cases b
    · simpa [(hJ _).eq_top ha γ le_rfl, bounded.top _ le_rfl] using term s s 0 (-r) (by ring)
    · simpa [(hJ _).eq_top ha γ le_rfl, bounded.top _ le_rfl] using term s 0 s (-r) (by ring)
  have dep (b S) : G.IsSupportedOnFactors {Factor.mark}ᶜ ((withCoeff G b).sub S) := (Ground.embOn_copy₂ _ _ (by simp) (by simp)).sub S
  refine ⟨fun s => (withCoeff G false).sub (Γ false) ⊔ ((withCoeff G true).sub (Γ true) ⊔ Z s),
    fun s s' h => sup_le_sup_left (sup_le_sup_left (iSup_mono fun j =>
      inf_le_inf_left _ ((τ false).right_mono (anti _ (by linarith)))) _) _,
    fun s => ⟨(dep _ _).sup ((dep _ _).sup (.iSup fun j => ?_)), fun b => ⟨?_, (last b s).trans (le_sup_of_le_right le_sup_right)⟩,
      fun s0 sa => ?_⟩⟩
  · rw [(hτ _).left, (hτ _).right, ← withCoeff_left]
    exact (dep _ _).inf (dep _ _)
  · cases b
    exacts [le_sup_left, le_sup_of_le_right le_sup_left]
  have corner : ∫ j in 0..s, max (j - (s - 2 * r)) 0 ≤ 4 * r ^ 2 := by
    have hφ : Antitone fun j => -max (j - (s - 2 * r)) 0 := fun _ _ h => by dsimp only; gcongr
    have h1 := (integral_antitone_mem hφ (le_max_right (s - 2 * r) 0)).1
    have h2 := (integral_antitone_mem hφ (max_le (show s - 2 * r ≤ s by linarith) s0)).1
    obtain c | c := le_total (s - 2 * r) 0 <;> simp only [max_eq_left, max_eq_right, c, intervalIntegral.integral_neg,
      intervalIntegral.integral_same, sub_self, max_self, sub_sub_cancel, show (0 : ℝ) ≤ 2 * r by positivity] at h1 h2 <;> nlinarith
  have upper (b) : relVal ((withCoeff G b).sub (Γ b)) (Z s) ≤
      u (!b) * (u b * (s * (s / 4 - r / 2 - weight x (A b) + ε) + 2 * r ^ 2)) := by
    rw [← (hτ b).right]
    refine ((hJ _).relVal_le_integral (τ b) (mono b s) s0 sa (((hτ b).left _).trans_le (last ..)) (inside b s) _).trans
      (mul_le_mul_of_nonneg_left ?_ (hu _).le)
    refine (intervalIntegral.integral_mono_on
      (g := fun j => u b * (((s - r) / 2 - weight x (A b) + ε) - j / 2 + max (j - (s - 2 * r)) 0 / 2)) s0
      (Antitone.intervalIntegrable fun _ _ h => relVal_mono le_rfl (mono b s h)) (Continuous.intervalIntegrable (by fun_prop) ..)
      fun j hj => ?_).trans ?_
    · exact (relVal_mono le_rfl (anti b (le_add_of_nonneg_right (le_max_right (j - (s - 2 * r)) 0)))).trans
        ((h b _ (by grind) (by grind)).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_sub]
    · refine mul_le_mul_of_nonneg_left ?_ (hu b).le
      simp only [intervalIntegral.integral_div, intervalIntegral.integral_const, integral_id, smul_eq_mul]
      linarith
    all_goals exact Continuous.intervalIntegrable (by fun_prop) ..
  have lower : u true * (u false * (s * (s / 2 - r - x.mean))) ≤ 1 - val (Z s) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hu _).le)
      ((hJ true).integral_le_codim (γ := γ) (τ false) (mono false s) s0 sa fun j => iSup_le fun i => ?_)
    · refine le_of_eq_of_le ?_ (intervalIntegral.integral_mono_on s0 (Continuous.intervalIntegrable (by fun_prop) ..)
        (Antitone.intervalIntegrable fun _ _ h => sub_le_sub_left (val_mono (mono false s h)) _)
        fun j hj => (hJ false).le_codim_along (t := s - r - j) ha (bounded.top _ (by linarith [hj.1])))
      simp only [sub_right_comm _ _ x.mean]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left fun j => j, integral_id]
      ring
    obtain c | c := le_total j i
    exacts [le_sup_of_le_left (inf_le_left.trans ((τ _).left_mono ((hJ _).antitone γ c))),
      le_sup_of_le_right (inf_le_right.trans ((τ _).right_mono (mono _ s c)))]
  have h1 := upper false
  have h2 := upper true
  have := hu false
  have := hu true
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  linear_combination h1 + h2 + lower + u false * u true * s * near +
    val_sup_sup_le ((withCoeff G false).sub (Γ false)) ((withCoeff G true).sub (Γ true)) (Z s)

omit [Fintype T] in
theorem Generates.codim_le {δ : Λ} (h : 0 < δ) {u D D' q : ℝ} {s : Finset T} {J : T → ℝ → G.Sub} {Γ H P : G.Sub} {A : T → G.Sub}
    (gen : Generates δ a u ε s J Γ A) (q0 : 0 < q) (hq : 1 - val P ≤ q)
    (upper : ∀ γ ∈ s, cod δ H (G.tensor.left P ⊔ G.tensor.right (A γ)) ≤ D)
    (lower : ∀ γ ∈ s, D' ≤ 1 - val (H ⊔ (G.tensor.left P ⊔ G.tensor.right (A γ)))) (b : Bool) {Z K : G.Red h}
    (hZ : G.reduce h (G.tensor.left (s.inf (J · a))) ≤ Z) (hΓ : G.reduce h ((withCoeff G b).sub Γ) ≤ K)
    (hH : G.reduce h ((withCoeff G !b).sub H) ≤ K) (hP : G.reduce h ((onJets G !b).sub P) ≤ K) (hK : (withMark G b).red h Z ≤ K) :
    1 - val K ≤ D * (1 - val Z) + u * (a * #s * (D - D') + q * ε) := by
  have jets (X) : G.reduce h ((onJets G b).sub X) = (withMark G b).red h (G.reduce h (G.tensor.left X)) := by
    rw [← Embedding.reduce_sub, withMark_left]
  have key := gen (fun X => (D * val (Z ⊔ G.reduce h (G.tensor.left X)) - val (K ⊔ G.reduce h ((onJets G b).sub X))) / q)
    (fun _ => (D - D') / q) ?_
  · simp only [sup_of_le_left hZ, sup_of_le_left ((jets _).trans_le ((OrderHomClass.mono _ hZ).trans hK)), TopHomClass.map_top,
      Bundle.reduce_top, sup_top_eq, val_red_top, sum_const, nsmul_eq_mul] at key
    field_simp at key
    linarith
  intro γ hγ X X' le
  obtain ⟨τ₁, r₁⟩ : ∃ τ, Reads G τ (withCoeff G !b) (withMark G b) :=
    exists_reads {.jets !b, .coeff} (Ground.embOn_copy₂ _ _ (by simp) (by simp)) (Ground.embOn_copy₂ _ _ (by simp) (by simp))
  obtain ⟨τ₂, r₂⟩ := exists_reads_jets (G := G) !b
  obtain ⟨τ₃, r₃⟩ := exists_reads_jets (G := G) b
  rw [Bool.not_not] at r₂
  specialize upper γ hγ
  specialize lower γ hγ
  have codim := (le_cod h ..).trans upper
  rw [cod_eq h] at upper
  set Y := H ⊔ (G.tensor.left P ⊔ G.tensor.right (A γ))
  set Y₀ := G.reduce h H ⊔ G.reduce h (G.tensor.left P ⊔ G.tensor.right (A γ)) with eY₀
  have Yle : Y₀ ≤ G.reduce h Y := sup_le (Bundle.reduce_mono h le_sup_left) (Bundle.reduce_mono h le_sup_right)
  have le₁ := Bundle.reduce_mono h (G.tensor.left_mono le)
  have le₂ := Bundle.reduce_mono h ((onJets G b).sub_le_sub.2 le)
  set x := G.reduce h ((onJets G b).sub X) with ex
  set x' := G.reduce h ((onJets G b).sub X') with ex'
  set y := G.reduce h ((withCoeff G !b).sub Y) with ey
  have first : relVal x (K ⊔ x') ≤ (1 - val Y) * relVal (G.reduce h (G.tensor.left X)) (Z ⊔ G.reduce h (G.tensor.left X')) +
      relVal (x ⊓ y) (K ⊔ x') := by
    have := τ₁.relVal_reduce_inf_redRight h (G.reduce h (G.tensor.left X))
      ((Z ⊔ G.reduce h (G.tensor.left X')) ⊓ G.reduce h (G.tensor.left X)) (le_top (a := Y))
    simp only [r₁.left, r₁.red, TopHomClass.map_top, Bundle.reduce_top, top_inf_eq, val_sub_top, relVal_inf_eq_of_le le_rfl,
      InfHomClass.map_inf, SupHomClass.map_sup ((withMark G b).red h), ← jets] at this
    rw [← this, sup_comm y]
    exact relVal_le_split inf_le_right (inf_le_left.trans (sup_le_sup_right hK _)) y
  have second : relVal (x ⊓ y) (K ⊔ x') ≤ (val X - val X') * (val Y - val Y₀) + relVal (x ⊓ τ₂.redRight h Y₀) (K ⊔ x') := by
    have := τ₂.relVal_reduce_inf_redRight h (G.reduce h Y) Y₀ le
    rw [relVal_of_ge Yle, Bundle.val_reduce, r₂.left, r₂.left, ← Tensor.reduce_right, r₂.right] at this
    have tri := relVal_triangle (x ⊓ y) ((x' ⊔ τ₂.redRight h Y₀) ⊓ x) (K ⊔ x')
    rwa [relVal_inf_eq_of_le inf_le_left, this, sup_inf_assoc_of_le _ le₂, sup_comm x', relVal_sup_eq_of_le le_sup_right,
      inf_comm _ x] at tri
  have third : relVal (x ⊓ τ₂.redRight h Y₀) (K ⊔ x') ≤ (1 - val P) * miss δ Γ (A γ) X X' := by
    rw [miss_eq h, ← val_sub_top (G := G), ← τ₃.relVal_reduce_inf_redRight h _ _ le_top, eY₀, reduce_left_sup, ← sup_assoc,
      SupHomClass.map_sup, ex, ← r₂.left, (τ₂.distributes_reduce h _ _ X).inf_sup, sup_comm (_ ⊓ _)]
    simp only [r₂.left, r₃.left, r₂.red, r₃.red, SupHomClass.map_sup, InfHomClass.map_inf, ← Embedding.reduce_sub,
      withCoeff_left, withCoeff_right, TopHomClass.map_top, Bundle.reduce_top, top_inf_eq]
    rw [relVal_sup_eq_of_le (inf_le_right.trans (le_sup_of_le_left (sup_le hH hP)))]
    exact relVal_mono le_rfl (sup_le (le_sup_of_le_left hP) (sup_le_sup_right hΓ _))
  have m0 : 0 ≤ miss δ Γ (A γ) X X' := miss_eq h Γ .. ▸ relVal_nonneg ..
  replace first := first.trans (add_le_add_left (mul_le_mul_of_nonneg_right codim (relVal_nonneg ..)) _)
  rw [← val_sup_sub le₁, ← val_sup_sub le₂] at first
  have := mul_le_mul_of_nonneg_left (show val Y - val Y₀ ≤ D - D' by linarith) (sub_nonneg.2 (val_mono le))
  have := mul_le_mul_of_nonneg_right hq m0
  field_simp
  linarith

end FontaineMazurTheory.Transfer
