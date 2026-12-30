import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.LinkedFrames

noncomputable section
namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set Lift

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

def Adds (N M : Space K P) (w γ : Weight P) (𝒰 : Set (Set P)) (κ κ' H e : ℝ) : Prop :=
  ∀ T : Set Site, T.Countable → N.sites ⊆ T → Disjoint T M.sites → ∀ J : Bool → K.Mod Unit,
    (∀ i, J i ∈ Icc (twist H (N * M).lat) (N * M).lat ∧ Lies (N * M).sites (J i)) → ∃ Γ ≤ M.source, On Tᶜ Γ ∧ κ * rk Γ = κ' * M.rank ∧
      ∀ i, ∀ θ ∈ Icc 0 H, N.Descends M Γ γ (fun _ => θ) (J i) e (e * κ) ∧ ∀ U ∈ 𝒰, N.Descends M Γ w (U.indicator fun _ => θ) (J i) e (e * κ)

variable {N M V : Space K P} {w γ v : Weight P} {𝒰 : Set (Set P)} {U : Set P} {m : P → ℝ} {κ κ' a b A H H' t ε e θ : ℝ} {I J J' : K.Mod Unit}

theorem Valid.hasExponent [w.IsMean] (n : N.Valid) (h : N.amb.Hulls w γ 𝒰 κ a b H' ε) (u : U ∈ 𝒰) (i : θ ∈ Icc 0 H) (o : 1 ≤ H) (l : H ≤ H')
    (r : H ≤ A) (la : A ≤ a) (lb : A ≤ b) (e1 : ε ≤ 1) (le : ε + 6 * H ^ 2 / A ≤ e) :
    ∃ D : Space K P, D.Valid ∧ D.toSample₂ = N.toSample₂ ∧ D.HasExponent w (U.indicator fun _ => θ) e := by
  obtain ⟨θ0, θ1⟩ := i
  have k : θ ≤ min a b := le_min (by linarith) (by linarith)
  obtain ⟨I, li, wi, s, g, c⟩ := h.upper u ⟨θ0, θ1.trans l⟩ k ⟨θ0, le_rfl⟩
  have lo := h.lower ⟨θ0, θ1.trans l⟩ k ⟨θ0, θ1.trans l⟩ li wi
  have A0 : 0 < A := by linarith
  have : 0 < a := by linarith
  have : 0 < b := by linarith
  have : 0 ≤ 6 * H ^ 2 / A := by positivity
  have key : θ - N.amb.share w θ I - w.prob U * θ ≤ 6 * H ^ 2 / A := by
    refine le_of_mul_le_mul_left (a := a * b) ?_ (by positivity)
    have := N.amb.share_nonneg w θ I n.amb li; have := w.prob_nonneg U
    have : 0 ≤ w.prob U * Lift.diagonal a b θ := mul_nonneg this (by unfold Lift.diagonal; nlinarith [sq_nonneg θ])
    have : 0 ≤ θ * ((a + b - θ) * N.amb.share w θ I + θ ^ 2) := by have : 0 ≤ a + b - θ := (by linarith); positivity
    have : (a + b) * θ * (θ + 1) ≤ (a + b) * H * (H + H) := by gcongr
    have : (1 + 1) * 1 ^ 2 ≤ (a + b) * H ^ 2 := by gcongr <;> linarith
    have : (a + b) * (3 * H ^ 2) ≤ a * b * (6 * H ^ 2 / A) := by rw [← mul_div_assoc, le_div_iff₀ A0]; nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (a + b) * A ≤ 2 * a * b) (sq_nonneg H)]
    grw [c, g, e1, sub_self, show Lift.diagonal a b 0 = 0 by simp [Lift.diagonal]] at lo
    linarith
  obtain ⟨T, cT, oT⟩ := exists_lies (I ⊔ twist θ N.lat)
  refine ⟨{ N with sites := N.sites ∪ T }, ⟨n.countable.union cT, On.inl n.source_on, fun z => On.inl (n.kernel_on z), n.rank_eq, n.rank_pos⟩, rfl,
    I ⊔ twist θ N.lat, sup_le li (twist_le _ θ0), ⟨θ, le_sup_right⟩, Lies.inr oT, (?_ : N.share w _ _ ≤ e), (?_ : (w fun z => len (twist _ N.lat) _) ≤ _)⟩
  · rw [← share_restrict (sup_le li (twist_le _ θ0))]; exact (N.amb.share_sup_twist _ θ I).trans_le (by linarith)
  have f (z) : len (twist (U.indicator (fun _ => θ) z) N.lat) (I ⊔ twist θ N.lat ⊔ sub (N.kernel z)) =
      θ * N.rank - N.amb.val θ I z - U.indicator (fun z => θ * N.rank - N.amb.val θ I z) z := by
    by_cases m : z ∈ U
    · simpa [m] using len_of_le (le_sup_of_le_left le_sup_right)
    have := (len_eq_of_le_left li (twist θ N.amb.source ⊔ sub (N.kernel z))).symm.trans (n.amb.val_source θ0 z)
    simpa [m, twist_zero, sup_assoc, Amb.val, eq_sub_iff_add_eq] using this
  have p := n.rank_pos
  simp only [f, w.map_sub, ← w.restrict_apply, Weight.map_sub, Weight.const, Weight.mass_restrict, Weight.IsMean.mass_eq]
  simp only [Amb.share_eq, amb_rank] at s key
  rw [← div_le_iff₀ p]; refine le_of_eq_of_le ?_ ((add_le_add s key).trans le); field_simp; ring

theorem Valid.exists_null (n : N.Valid) (v : Weight P) (o : ∀ z, m z ∈ Icc 0 H) (H0 : 0 ≤ H) (k : 0 < κ) (p : 0 < t) (l : I ≤ N.lat) (i : N.lat ≲ I)
    (s : N.share v m I ≤ t ^ 3) (c : N.amb.colen κ I ≤ A) :
    ∃ J, (J ∈ Icc (twist H N.lat) N.lat ∧ Lies N.sites J) ∧ len I J ≤ t * (κ * N.rank) ∧ N.share v m J ≤ A * t ^ 2 + t ^ 3 := by
  have := Bdd.of_mem o; have r := n.rank_pos
  have h := v.isLenMinimiser (κ / t ^ 2) N.lat (ValuedField.vanish N.lat N.kernel m)
  refine ⟨_, ⟨⟨h.le_of_lenShare (twist_le _ H0) (v.lenShare_eq_zero fun z => le_sup_of_le_left (twist_le_twist (o z).2 le_rfl)), h.le⟩,
    v.lies_lenMinimiser _ n.countable n.lies fun z => (Lies _).sup (Lies.twist n.lies _) (lies_sub.2 (n.kernel_on z))⟩, ?_, ?_⟩
  · grw [h.len_le l, v.lenShare_quot_le _ I _, n.lenShare_eq, s]; apply le_of_eq; field_simp
  · have x := h.cost_minimiser_length_le l i
    rw [Amb.colen, amb_source, amb_rank, div_le_iff₀ (mul_pos k r)] at c
    grw [c, ← len_nonneg, n.lenShare_eq, n.lenShare_eq, s] at x
    refine le_of_mul_le_mul_left (a := κ / t ^ 2 * N.rank) ?_ (by positivity)
    convert x using 1 <;> field_simp; ring

theorem Valid.within_of_descends (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) (p : 0 ≤ H) (l : twist H (N * M).lat ≤ J')
    (h : ∀ I ≤ N.lat, Lies N.sites I → I * M.lat ≤ J' → I ≤ J) : N.lat ≲ J :=
  ⟨H, h _ (twist_le _ p) (Lies.twist n.lies _) (by rwa [twist_mul, ← lat_mul n k d])⟩

namespace Adds
variable [w.IsMean] (h : N.Adds M w γ 𝒰 κ κ' H (t ^ 3)) (n : N.Valid) (n' : M.Valid) (d : Disjoint N.sites M.sites) (k : 0 < κ) (k' : 0 < κ')
  (o : 1 ≤ H) (τ : t ∈ Ioc 0 (1 / 4)) (la : a ∈ Icc 0 H) (lb : b ∈ Icc 0 H)
include h n n' d k k' o τ la lb

theorem passes (u : univ ∈ 𝒰) (bal : N.toSample₂.BalancedAt w H (t ^ 3) (a * b * κ)) (sp : (N * M).Spanned w γ κ' (a * b) (t ^ 3)) (v : V.Valid)
    (e : Disjoint (N * M).sites V.sites) : N.amb.Passes (N * M).amb V.amb w γ κ κ' H (3 * H ^ 3 * t) := by
  obtain ⟨⟨t0, t1⟩, ⟨_, _⟩, ⟨_, _⟩, R, oR, x, s⟩ := And.intro τ (And.intro la (And.intro lb sp))
  have nm := n.mul n' d; have := n.rank_pos; have := n'.rank_pos; have H0 : 0 < H := by linarith
  have ⟨e₁, e₂⟩ := disjoint_union_left.1 e
  have t2 : t ^ 2 ≤ t / 4 := by nlinarith
  have t3 : t ^ 3 ≤ t / 4 := by nlinarith
  have H3 : H ≤ H ^ 3 := le_self_pow₀ o (by simp)
  set Z := (N * M).lat ⊓ sub R ⊔ twist H (N * M).lat
  have lz : Z ≤ (N * M).lat := sup_le inf_le_left (twist_le _ H0.le)
  have wz : (N * M).lat ≲ Z := ⟨H, le_sup_right⟩
  have oz : Lies (N * M).sites Z := by have := nm.lies; unfold Z; sites
  have sz : ∀ u ∈ ({w, γ} : Set _), (N * M).share u (fun _ => H) Z ≤ H * t ^ 3 := fun u m => by
    grw [nm.share_rel_le u R fun _ => le_refl H]; gcongr; rw [div_le_iff₀ nm.rank_pos]
    have := w.share_nonneg (N * M).kernel R; have := γ.share_nonneg (N * M).kernel R
    rcases m with rfl | rfl <;> linarith
  obtain ⟨Γ, l, oΓ, r, D⟩ := h _ (n.countable.union v.countable) subset_union_left (d.union_left e₂.symm) (fun _ => Z) fun _ => ⟨⟨le_sup_right, lz⟩, oz⟩
  obtain ⟨J, lj, oj, big, sj, lost⟩ := (D true H ⟨H0.le, le_rfl⟩).2 _ u t ⟨t0, by linarith⟩
  have wj := n.within_of_descends n' d H0.le le_sup_right big; have := n.lies; have := n'.lies
  have le : N.lat * ValuedField.lat Γ ≤ (N * M).lat := by rw [lat_mul n n' d]; gcongr; exact inf_le_inf_right _ (sub.mono l)
  have fill : (N * M).amb.colen κ' (N.lat * ValuedField.lat Γ ⊔ Z) ≤ 3 * H ^ 3 * t := by
    rw [indicator_univ] at sj
    have sj : N.share w (fun _ => H) J ≤ 2 * H * t ^ 2 := le_of_mul_le_mul_left (by nlinarith [sz w (by simp), pow_pos t0 3]) t0
    have h₁ := n.le_len bal (m := fun _ => H) (fun _ => ⟨H0.le, le_rfl⟩) lj wj
    have w₁ : N.lat * ValuedField.lat Γ ≲ J * ValuedField.lat Γ := wj.mul (by within)
    have h₂ := len_triangle (N.lat * ValuedField.lat Γ) (N.lat * ValuedField.lat Γ ⊓ Z) (J * ValuedField.lat Γ)
    have h₃ := len_eq_of_le_left le Z wz
    have h₄ : len (N * M).lat Z = H * exc (N * M).source R := by
      rw [← span_lat (N * M).source, ← len_target _ _ H0.le]
      exact len_congr_right (by rw [inf_of_le_right lz, inf_comm, sup_inf_assoc_of_le _ (twist_le _ H0.le), sup_comm, inf_comm])
    rw [len_inf, len_mul_left _ J _ wj, fibreRank_lat] at h₂
    grw [w.const, Weight.IsMean.mass_eq, sj, t2, (by linarith : t ^ 3 ≤ t / 2)] at h₁
    have h₅ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (rk_nonneg Γ) (by linarith : 0 ≤ 1 - t))
    rw [Amb.colen, amb_rank, div_le_iff₀ (mul_pos k' nm.rank_pos)]
    calc _ ≤ (H * (a * b + t ^ 3) - a * b * H * (1 - t) ^ 2 + t ^ 3) * (κ' * (N * M).rank) := by
          have := mul_le_mul_of_nonneg_left x H0.le
          simp only [mul_rank, amb_source] at this ⊢
          linear_combination this + h₅ + h₂ + lost - h₃ + h₄ + (t ^ 3 - a * b * H * (1 - t) ^ 2) * N.rank * r
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_pos k' nm.rank_pos).le
          have : a * b * H * t ≤ H * H * H * t := by gcongr
          have : 0 ≤ a * b * H * t ^ 2 := by positivity
          linarith [mul_le_mul H3 t3 (by positivity) (by positivity), le_mul_of_one_le_left t0.le (o.trans H3)]
  have sz (u m) : (N * M).amb.share u H Z ≤ 3 * H ^ 3 * t := (sz u m).trans (by gcongr <;> linarith)
  replace wz : (N * M).amb.source ≲ N.lat * ValuedField.lat Γ ⊔ Z := wz.trans_le le_sup_right
  change _ ≤ (N * M).amb.source at lz
  rw [ambient_mul_of_disjoint n n' d] at *
  exact Amb.passes_mul n.amb n'.amb v.amb e₁ (d.union_left e₂.symm) k k' (inf_le_inf_right _ (sub.mono l)) (lies_lat.2 oΓ) (by rwa [← span_lat Γ] at r) lz
    (Lies.compl oz e.symm) wz sz fill

theorem upperHalf (x : (N * M).amb.UpperHalf w γ 𝒰 κ' a b H (t ^ 3)) : N.amb.UpperHalf w γ 𝒰 κ a b H (24 * H ^ 3 * t) := fun U m θ u i c p => by
  obtain ⟨I, li, wi, s, g, col⟩ := x u i c p
  obtain ⟨⟨t0, t1⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro τ (And.intro la (And.intro lb (le_min_iff.1 c)))
  have nm := n.mul n' d; have := n.rank_pos; have := n'.rank_pos; have H0 : 0 < H := by linarith
  have p' : m ∈ Icc 0 H := ⟨p.1, p.2.trans i.2⟩
  have t2 : t ^ 2 ≤ t / 4 := by nlinarith
  have t3 : t ^ 3 ≤ t / 4 := by nlinarith
  have H3 : 1 ≤ H ^ 3 := one_le_pow₀ o
  have := le_mul_of_one_le_left t0.le H3
  have B : (N * M).amb.colen κ' I ≤ 4 * H ^ 3 := by
    have D {x} (_ : 0 ≤ x) (_ : x ≤ θ) : 0 ≤ Lift.diagonal a b x ∧ Lift.diagonal a b x ≤ H ^ 3 := by
      have : (a + b) * x ^ 2 ≤ (H + H) * H ^ 2 := by gcongr; linarith
      have : x * x ^ 2 ≤ (a + b) * x ^ 2 := by gcongr; linarith
      have : 0 ≤ x ^ 3 := by positivity
      unfold Lift.diagonal; constructor <;> linarith
    have := D i.1 le_rfl; have := D (sub_nonneg.2 p.2) (sub_le_self _ p.1)
    have : a * b * m ≤ H * H * H := by gcongr; exacts [p.1, p'.2]
    have := mul_le_mul_of_nonneg_left (by linarith : a * b * m + Lift.diagonal a b (θ - m) - Lift.diagonal a b θ ≤ 2 * H ^ 3) (w.prob_nonneg U)
    linarith [mul_le_of_le_one_left (zero_le_one.trans H3) (w.prob_le_one U)]
  obtain ⟨I₁, f₁, l₁, s₁⟩ := nm.exists_null w (indicator_mem p' U) H0.le k' t0 li wi (share_restrict li w U m ▸ s) B
  obtain ⟨I₂, f₂, l₂, s₂⟩ := nm.exists_null γ (fun _ => i) H0.le k' t0 li wi g B
  obtain ⟨Γ, l, oΓ, r, D⟩ := h _ n.countable le_rfl d (cond · I₁ I₂) (Bool.forall_bool.2 ⟨f₂, f₁⟩)
  obtain ⟨J₁, j₁, o₁, b₁, σ₁, c₁⟩ := (D true m p').2 _ u t ⟨t0, by linarith⟩
  obtain ⟨J₂, j₂, o₂, b₂, σ₂, c₂⟩ := (D false θ i).1 t ⟨t0, by linarith⟩
  simp only [cond] at σ₁ σ₂ c₁ c₂
  have w₁ := n.within_of_descends n' d H0.le f₁.1.1 b₁; have w₂ := n.within_of_descends n' d H0.le f₂.1.1 b₂
  have small {x y : ℝ} (_ : t * x ≤ y + t ^ 3) (_ : y ≤ 4 * H ^ 3 * t ^ 2 + t ^ 3) : x ≤ 24 * H ^ 3 * t :=
    (le_of_mul_le_mul_left (c := 4 * H ^ 3 * t + 2 * t ^ 2) (by linarith) t0).trans (by linarith)
  refine ⟨J₁ ⊓ J₂, inf_le_of_left_le j₁, w₁.inf w₂, (N.amb.share_le_share _ m inf_le_left n.amb j₁).trans (share_restrict j₁ w U m ▸ small σ₁ s₁),
    (N.amb.share_le_share _ θ inf_le_right n.amb j₂).trans (small σ₂ s₂), ?_⟩
  have := n.lies; have := n'.lies; have oΓ := lies_lat.2 oΓ
  have fr := fibreRank_lat Γ; have := rk_nonneg Γ; have lΓ : ValuedField.lat Γ ≤ M.lat := inf_le_inf_right _ (sub.mono l)
  generalize ValuedField.lat Γ = G at *
  have le : N.lat * G ≤ (N * M).lat := by rw [lat_mul n n' d]; gcongr
  have v₁ : N.lat * G ≲ J₁ * G := w₁.mul (by within)
  have v₂ : N.lat * G ≲ J₂ * G := w₂.mul (by within)
  have u₁ : (N * M).lat ≲ I₁ := ⟨H, f₁.1.1⟩; have u₂ : (N * M).lat ≲ I₂ := ⟨H, f₂.1.1⟩
  rw [amb_source] at li wi
  have key := len_triangle (N.lat * G) (N.lat * G ⊓ (I₁ ⊓ I₂)) (J₁ * G ⊓ J₂ * G)
  rw [len_inf, inf_inf_distrib_left] at key
  grw [len_inf_inf (N.lat * G ⊓ I₁) (N.lat * G ⊓ I₂) (J₁ * G) (J₂ * G), len_mono_left le (I₁ ⊓ I₂), len_triangle (N * M).lat I (I₁ ⊓ I₂), len_inf_le I I₁ I₂,
    l₁, l₂, c₁, c₂, len_mono_right N.lat (inf_le_left : J₁ ⊓ J₂ ≤ J₁), len_mono_right N.lat (inf_le_right : J₁ ⊓ J₂ ≤ J₂)] at key
  rw [← inf_mul_eq, len_mul_left _ _ G (w₁.inf w₂), fr, show rk Γ = κ' * M.rank / κ by rw [← r]; field_simp] at key
  have key : (1 - 2 * t) * N.amb.colen κ (J₁ ⊓ J₂) ≤ (N * M).amb.colen κ' I + 2 * t + 2 * t ^ 3 := by
    rw [← sub_nonneg] at key ⊢
    convert div_nonneg key (mul_pos k' nm.rank_pos).le using 1
    simp only [Amb.colen, amb_source, amb_rank, mul_rank]; field_simp; ring
  generalize N.amb.colen κ (J₁ ⊓ J₂) = x at key
  have : x ≤ 10 * H ^ 3 := by
    by_contra! c; linarith [mul_le_mul_of_nonneg_right t1 (by linarith : 0 ≤ x)]
  linarith [mul_le_mul_of_nonneg_left this t0.le]

variable (u : univ ∈ 𝒰) (bal : N.toSample₂.BalancedAt w H (t ^ 3) (a * b * κ)) (sp : (N * M).Spanned w γ κ' (a * b) (t ^ 3))
include u bal sp

theorem descend {Y} (x : (N * M).toSample₂.Hulls w γ 𝒰 κ' a b H (t ^ 3)) (y : (N * M).toSample₂.Matches Y γ κ' a b A H (t ^ 3)) (lA : A ∈ Icc 0 H) :
    N.toSample₂.Hulls w γ 𝒰 κ a b H (24 * H ^ 6 * t) ∧ N.toSample₂.Matches Y γ κ a b A H (24 * H ^ 6 * t) := by
  have := w.nonempty; have nm := n.mul n' d; replace x := x _ nm rfl; have t0 := τ.1
  have p {V} := h.passes (V := V) n n' d k k' o τ la lb u bal sp
  have f (i) (l : i ≤ 6 := by norm_num) : H ^ i * t ≤ H ^ 6 * t := by gcongr
  have t3 : t ^ 3 ≤ t := pow_le_of_le_one t0.le (by linarith [τ.2]) (by simp)
  refine ⟨n.hulls_iff.2 ⟨@(Amb.LowerHalf.of_passes @x.lower (p .one (by simp)) rfl la.2 lb.2 (by positivity) (by linarith [f 0, f 3, f 5])), fun u i c m => ?_⟩, ?_⟩
  · obtain ⟨I, l, w, _, _, _⟩ := h.upperHalf n n' d k k' o τ la lb @x.upper u i c m
    exact ⟨I, l, w, by linarith [f 3], by linarith [f 3], by linarith [f 3]⟩
  rintro N' W m w e p' rfl
  obtain ⟨V, v, t, -, q⟩ := Space.exists_off (congrFun w.rank_toSample) w.rank_pos nm.countable
  exact (n.matches_iff v (disjoint_union_left.1 t).1).2
    ((y _ V nm v t rfl q).of_passes (p v t) la.2 lb.2 lA (by positivity) (by linarith [f 0, f 4])) N' W m w e p' q.symm

end Adds
end RankTwoForms.Heights.Space
