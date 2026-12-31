import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CupProduct
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset Filter Topology

variable [Datum] {ι α : Type} {L : (Γ → ℝ) → (Fin 2 → G) → ℝ} {U : Set G}

structure IsSeries (L : (Γ → ℝ) → (Fin 2 → G) → ℝ) : Prop where
  mem {α : Type} {φ : α → Γ → ℝ} (S : Submodule ℝ (α → ℝ)) : IsClosed (S : Set (α → ℝ)) → (∀ a, IsLocal (φ a)) → (∀ γ, (φ · γ) ∈ S) →
    ∀ g, (fun a => L (φ a) g) ∈ S
  smul {φ φ'} (δ : Fin 2 → Γ) : IsLocal φ → IsLocal φ' → (∀ γ, φ (δ 1 * γ * (δ 0)⁻¹) = φ' γ) → ∀ g, L φ (δ • g) = L φ' g
  measurable {φ} : IsLocal φ → Measurable (L φ)
  bounded {φ} : IsLocal φ → ∃ C, ∀ g, |L φ g| ≤ C

theorem IsSeries.linear (h : IsSeries L) {n} (c : Fin n → ℝ) {φ : Fin n → Γ → ℝ} (l : ∀ a, IsLocal (φ a)) (e : ∀ γ, ∑ a, φ a γ * c a = 0) (g) :
    ∑ a, L (φ a) g * c a = 0 := h.mem (Fintype.linearCombination ℝ c).ker (Submodule.closed_of_finiteDimensional _) l e g

theorem isSeries_series (m : MeasurableSet U) (c : IsCompact (closure U)) : IsSeries (series (U.indicator 1)) where
  mem {_ φ} S k l e g := by
    refine k.mem_of_tendsto (b := (SummationFilter.unconditional Γ).filter) (Pi.hasSum.2 fun a => ?_) <| .of_forall fun s =>
      S.sum_mem (t := s) fun γ _ => S.smul_mem (U.indicator 1 ((g 1)⁻¹ * γ • g 0)) (e γ)
    obtain ⟨N, n⟩ := (l a).exists_card_le c
    have f : (support fun γ : Γ => U.indicator 1 ((g 1)⁻¹ * γ • g 0) * φ a γ).Finite :=
      (Set.finite_of_encard_le_coe (n (g 0) (g 1))).subset fun _ => by simp
    rw [series, ← tsum_eq_finsum (L := .unconditional _) f]; exact (summable_of_hasFiniteSupport f).hasSum
  smul δ _ _ e g := by
    rw [series, ← finsum_comp_equiv ((Equiv.mulLeft (δ 1)).trans (.mulRight (δ 0)⁻¹))]
    exact finsum_congr fun γ => congrArg₂ _ (by simp [Γ.smul_G, mul_assoc]) (e γ)
  measurable l := l.measurable_series c m
  bounded l := l.bounded_series c

theorem IsSeries.sum (s : Finset α) (c : α → ℝ) {L : α → (Γ → ℝ) → _} (h : ∀ a ∈ s, IsSeries (L a)) : IsSeries fun φ g => ∑ a ∈ s, c a * L a φ g where
  mem S k l e g := by convert S.sum_mem fun a m => S.smul_mem (c a) ((h a m).mem S k l e g); simp
  smul δ l l' e g := sum_congr rfl fun a m => by rw [(h a m).smul δ l l' e]
  measurable l := Finset.measurable_sum _ fun a m => ((h a m).measurable l).const_mul _
  bounded l := by
    choose! C b using fun a m => (h a m).bounded l
    exact ⟨_, fun g => norm_sum_le_of_le s fun a m => norm_mul_le_of_le (a₁ := c a) le_rfl (b a m g)⟩

theorem IsSeries.limit {T : ℕ → (Γ → ℝ) → _} (h : ∀ n, IsSeries (T n)) (t : ∀ {φ}, IsLocal φ → TendstoUniformly (T · φ) (L φ) atTop) : IsSeries L where
  mem S k l e g := k.mem_of_tendsto (tendsto_pi_nhds.2 fun a => (t (l a)).tendsto_at g) (.of_forall fun n => (h n).mem S k l e g)
  smul δ l l' e g := tendsto_nhds_unique (((t l).tendsto_at _).congr fun n => (h n).smul δ l l' e g) ((t l').tendsto_at g)
  measurable l := measurable_of_tendsto_metrizable (fun n => (h n).measurable l) (tendsto_pi_nhds.2 (t l).tendsto_at)
  bounded l := by
    obtain ⟨n, d⟩ := (Metric.tendstoUniformly_iff.1 (t l) 1 one_pos).exists
    obtain ⟨C, b⟩ := (h n).bounded l
    exact ⟨C + 1, fun g => by have := b g; have : |_| < _ := d g; grind⟩

def move [MulAction Γ α] (e : Fin 2 → ι) (γ : Γ) (v : ι → α) : Fin 2 → α := ![γ, 1] • (v ∘ e)

theorem move_eq [MulAction Γ α] (e : Fin 2 → ι) (γ : Γ) (v : ι → α) : move e γ v = ![γ • v (e 0), v (e 1)] := by ext i; fin_cases i <;> simp [move]

theorem move_smul [MulAction Γ α] (e : Fin 2 → ι) (δ : ι → Γ) (γ : Γ) (v : ι → α) :
    move e (δ (e 1) * γ * (δ (e 0))⁻¹) (δ • v) = δ (e 1) • move e γ v := by simp [move_eq, mul_smul]

theorem Together.move {κ κ' : Type} {v : κ → Corner ι} {x : κ' → Pt ι} (h : Together v x) (e γ) : Together (move e γ <| v ·) (move e γ <| x ·) :=
  (together_smul (v := (v · ∘ e)) (x := (x · ∘ e)) ![γ, 1]).2 fun _ => h _

theorem Pos.smul_eq_of {x : Pos} {γ δ : Γ} (h : ∀ u, x u ≠ 0 → γ • u = δ • u) : γ • x = δ • x := by
  ext u; have := h (γ⁻¹ • u); have := h (δ⁻¹ • u); have := inv_smul_smul δ (γ⁻¹ • u); have := inv_smul_smul γ (δ⁻¹ • u)
  simp only [smul_inv_smul, Pos.smul_val] at *; grind

structure IsNear (Φ : Corner (Fin 2) → Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ) : Prop where
  smul (γ : Γ) (v w x y) : Φ (γ • v) (γ • w) (γ • x) (γ • y) = Φ v w x y
  finite (u) : {t | Φ ![t, u] ≠ 0}.Finite

variable {Φ : Corner (Fin 2) → Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ} (e : Fin 2 → ι)

variable (Φ) in
def orbit (v w : Corner ι) (x y : Pt ι) (γ : Γ) : ℝ := Φ (move e γ v) (move e γ w) (move e γ x) (move e γ y)

theorem IsNear.isLocal (h : IsNear Φ) (v w x y) : IsLocal (orbit Φ e v w x y) := by
  have f (x : Pos) : (support x).Finite := let ⟨_, s⟩ := x.isSimplex; (Set.finite_range _).subset s
  refine ⟨⟨((((f (x (e 0))).union (f (y (e 0)))).insert (v (e 0))).insert (w (e 0))).toFinset, fun γ δ k => ?_⟩, v (e 0), (h.finite (v (e 1))).subset ?_⟩
  · simp only [orbit, move_eq]
    rw [k (v _) (by simp), k (w _) (by simp), Pos.smul_eq_of fun u n => k u (by simp [n]), Pos.smul_eq_of (γ := γ) fun u n => k u (by simp [n])]
  · rintro _ ⟨γ, n, rfl⟩ z; simp [orbit, move_eq, z] at n

variable (L Φ) in
def lift : Link ι := fun g v w x y => L (orbit Φ e v w x y) (g ∘ e)

theorem IsNear.admissible (h : IsNear Φ) (l : IsSeries L) :
    Admissible fun g (s : (Corner ι × Corner ι) × Pt ι × Pt ι) => lift L Φ e g s.1.1 s.1.2 s.2.1 s.2.2 :=
  ⟨fun δ g _ => l.smul (δ ∘ e) (h.isLocal ..) (h.isLocal ..) (by simp [orbit, move_smul, h.smul]) (g ∘ e),
    fun _ => (l.measurable (h.isLocal ..)).comp (.of_eval fun _ => measurable_pi_apply _),
    fun _ => (l.bounded (h.isLocal ..)).imp fun _ h _ => h _⟩

namespace Diagonal

variable (D : Diagonal) [Finite ι]

theorem near_A : IsNear D.A := ⟨D.A_smul, fun u => (D.finite u).subset fun _ => .inr⟩

theorem near_Θ : IsNear fun v _ => D.Θ v := ⟨fun γ v _ => D.Θ_smul γ v, fun u => (D.finite u).subset fun _ n => .inl fun z => n (funext fun _ => z)⟩

theorem isLink (l : IsSeries L) : IsLink (lift L D.A e) where
  admissible := D.near_A.admissible e l
  affine g v w y := by
    refine l.mem (affineOn _) (isClosed_affineOn v fun x (t : Together _ _) => t.mono (by simp) (by simp)) (fun _ => D.near_A.isLocal ..) (fun γ => ?_) _
    obtain ⟨a, m, h⟩ := D.affine (move e γ v) (move e γ w) (move e γ y)
    exact ⟨_, comp_mem_affines (smul_mem_affines m ![γ, 1]) e, fun x t => h (move e γ x) ((t.move e γ).mono (by simp) (by simp))⟩
  anti g u v w x y t := by
    have := l.linear ![1, -1, 1, 1, -1, 1] (fun a => D.near_A.isLocal e (![v, u, u, v, u, u] a) (![w, w, v, w, w, v] a) (![x, x, x, y, y, y] a)
      (![y, y, y, x, x, x] a)) (fun γ => ?_) (g ∘ e)
    · simp [Fin.sum_univ_succ] at this; simp only [Link.d, lift]; linarith
    have := D.anti (u := move e γ u) (v := move e γ v) (w := move e γ w) (x := move e γ x) (y := move e γ y)
      ((t.move e γ).mono (by simp [Fin.forall_fin_succ, Fin.exists_fin_succ]) (by simp))
    simp [Fin.sum_univ_succ, orbit]; linarith

theorem links {M : Mesh ι} (f : D.Fits M e) (i : Injective e) (l : IsSeries (series (U.indicator 1))) :
    M.Links (D.theta (U.indicator 1) e) (lift (series (U.indicator 1)) D.A e) where
  isLink := D.isLink e l
  admissible := (D.near_Θ.admissible e l).comp (fun s : Corner ι × _ => ((s.1, s.1), s.2)) fun _ _ => rfl
  eq g v w x y := fun ⟨z, a, b, c, d⟩ => by
    have := l.linear ![1, -1, -1, -1] (φ := ![orbit (fun v _ => D.Θ v) e v v x y, orbit (fun v _ => D.Θ v) e w w x y, orbit D.A e v w x y, orbit D.A e v w y x])
      (by simp [Fin.forall_fin_succ, D.near_A.isLocal, D.near_Θ.isLocal]) (fun γ => ?_) (g ∘ e)
    · simp [Fin.sum_univ_succ] at this
      change lift _ (fun v _ => D.Θ v) e g v v x y - lift _ (fun v _ => D.Θ v) e g w w x y = _; simp only [lift]; linarith
    obtain ⟨δ, h : δ ∘ e = _⟩ := i.surjective_comp_right ![γ, 1]
    have m {α} [MulAction Γ α] (v : ι → α) : move e γ v = (δ • v) ∘ e := by rw [move, ← h]; rfl
    have := @f (δ • v) (δ • w) (δ • x) (δ • y) (δ • z) (by simpa [Corner.Sees] using a) (by simpa [Corner.Sees] using b) (by rwa [M.smul]) (by rwa [M.smul])
    simp [Fin.sum_univ_succ, orbit, m]; linarith

end Diagonal

end SteinbergRankThree.Picard.Minors
