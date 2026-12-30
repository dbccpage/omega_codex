import Gln.GaussianModel.Foundations.Moduli.Germ.Profile

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Germs
open Filter Topology Set Rules GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {ℓ R a r : ℝ} {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ n, Tensor (Ω n)]
  (g : Germs c ℓ 𝒰 Ω) {X Y : ∀ n, (Ω n).Sub Unit} {i j : Fin 4}

def wider (h : Fin 4 → ℝ) : Filter I := 𝓟 {n | g.h n = h} ⊓ atTop.comap fun n i => (g.leg n i).width

theorem wider_h (h) : ∀ᶠ n in g.wider h, g.h n = h := mem_inf_of_left (mem_principal_self _)

theorem wider_ge (h) (w : ℝ) : ∀ᶠ n in g.wider h, ∀ i, w ≤ (g.leg n i).width :=
  mem_inf_of_right (preimage_mem_comap (mem_atTop fun _ => w))

theorem tendsto_width (h i) : Tendsto (fun n => (g.leg n i).width) (g.wider h) atTop := tendsto_atTop.2 fun w => (g.wider_ge h w).mono fun _ h => h i

theorem eventually {p : I → Prop} (H : ∀ᶠ h in 𝓝 0, ∀ᶠ n in g.wider h, p n) : ∀ᶠ n in 𝒰, p n := by
  have K h (e : ∀ᶠ n in g.wider h, p n) : ∃ W : Fin 4 → ℝ, ∀ n, (∀ i, W i ≤ (g.leg n i).width) → g.h n = h → p n := by
    rw [wider, inf_comm, eventually_inf_principal, (atTop_basis.comap _).eventually_iff] at e; exact e.imp fun _ h n l => h.2 l
  choose! W K using K
  filter_upwards [(tendsto_pi_nhds.2 g.shrinks).eventually H, eventually_all.2 fun i => g.wide (W · i) i] with n e l using K _ e n l rfl

theorem _root_.GaussianFoundations.Moduli.Germ.eventually_short {p : ℝ → ℝ → Prop} (i j : Fin 4) (H : ∃ r > 0, ∀ h₁ < r, ∀ h₂ < r, p h₁ h₂) :
    ∀ᶠ h : Fin 4 → ℝ in 𝓝 0, p (h i) (h j) := by
  obtain ⟨r, q, H⟩ := H
  have e i : ∀ᶠ h : Fin 4 → ℝ in 𝓝 0, h i < r := (continuous_apply i).continuousAt.eventually_lt_const q
  filter_upwards [e i, e j] with h a b using H _ a _ b

include g in
theorem unbounded : Unbounded (𝒰 : Filter I) := .of_tendsto (tendsto_atTop.2 fun w => g.wide (fun _ => w) 0)

abbrev μ (h : Fin 4 → ℝ) (i : Fin 4) : ℝ := mass (θ (g.z i) (h i))

theorem μ_pos (n i) : 0 < g.μ (g.h n) i := mass_θ_pos (g.h_pos n i)

theorem x_eq (p : 0 ≤ a) (i n) : g.x i a n = g.point n ((g.leg n i).K (a • θ (g.z i) (g.h n i))) := by rw [x, max_eq_left p]

theorem x_anti (i n) : Antitone (g.x i · n) := fun a b l => (g.point n).mono ((g.leg n i).alg_K _) ((g.leg n i).alg_K _) <|
  Factor.K_anti _ (profile_θ.smul le_sup_right) (profile_θ.smul le_sup_right) (smul_le_smul_of_nonneg_right (by gcongr) profile_θ.1)

theorem corank_x_eq (p : 0 ≤ a) (i n) : 1 - rk (g.x i a n) = min (a * g.μ (g.h n) i) (g.leg n i).width / (g.leg n i).width := by
  rw [eq_div_iff (g.leg n i).width_pos.ne', g.x_eq p, (g.point n).rk_eq ((g.leg n i).alg_K _), mul_comm, mul_sub, Factor.rk_K _ (profile_θ.smul p),
    ← min_sub_sub_left]
  simp

theorem eventually_corank_x_eq (p : 0 ≤ a) (i) : ∀ᶠ n in 𝒰, 1 - rk (g.x i a n) = a * g.μ (g.h n) i / (g.leg n i).width :=
  (g.wide (a * g.μ · i) i).mono fun n l => by rw [g.corank_x_eq p, min_eq_left l]

def sites (S : Set (Fin 4)) (n : I) : Set Site := ⋃ i ∈ S, (g.leg n i).sites

theorem sub_sites {S} (m : i ∈ S) (n) : (g.leg n i).sites ⊆ g.sites S n := subset_biUnion_of_mem (u := fun i => (g.leg n i).sites) m

theorem disjoint_sites {S T} (d : Disjoint S T) (n) : Disjoint (g.sites S n) (g.sites T n) := by
  simp only [sites, disjoint_iUnion_left, disjoint_iUnion_right]; exact fun _ a _ b => g.disjoint n (d.ne_of_mem b a)

theorem on_x {S} (m : i ∈ S) (a n) : On (g.sites S n) (g.x i a n) := (g.point n).on ((g.leg n i).alg_K _) (Factor.on_K' _ (g.sub_sites m n))

theorem on_sup (S : Finset (Fin 4)) (R : Fin 4 → ℝ) (n) : On (g.sites S n) (S.sup fun i => g.x i (R i) n) := Class.finsetSup _ fun _ m => g.on_x m ..

theorem excess_sup_x_eq_mul_prod {S : Set (Fin 4)} {n} {X Y : (Ω n).Sub Unit} (o : On (g.sites S n) X) (o' : On (g.sites S n) Y) (R : Fin 4 → ℝ) (T : Finset (Fin 4))
    (d : ∀ i ∈ T, i ∉ S) : exc X (Y ⊔ T.sup fun i => g.x i (R i) n) = exc X Y * ∏ i ∈ T, (1 - rk (g.x i (R i) n)) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons i T m ih =>
    rw [Finset.forall_mem_cons] at d
    have H {S Z} (o : On (g.sites S n) (Z : (Ω n).Sub Unit)) (m : i ∉ S) : Indep Z (g.x i (R i) n) :=
      On.indep o (g.on_x (S := {i}) rfl ..) (g.disjoint_sites (by simpa) n)
    have y := (H o' d.1).sup_left (H (g.on_sup T R n) m)
    rw [Finset.sup_cons, Finset.prod_cons, mul_left_comm, ← ih d.2, sup_comm (g.x ..), ← sup_assoc, exc, ← sup_assoc, y.rk_sup,
      ((H o d.1).sup_left y).rk_sup, exc]
    ring

theorem excess_top_floor (R n) : exc ⊤ (g.floor R n) = ∏ i, (1 - rk (g.x i (R i) n)) := by
  simpa [floor] using g.excess_sup_x_eq_mul_prod (S := ∅) (Class.top _) (Class.bot _) R .univ (by simp)

theorem corank_x_eq_pos (p : 0 < a) (i n) : 0 < 1 - rk (g.x i a n) := by
  have := g.μ_pos n i; have := (g.leg n i).width_pos; rw [g.corank_x_eq p.le]; positivity

theorem floor_lt {R : Fin 4 → ℝ} (p : ∀ i, 0 < R i) (n) : g.floor R n < ⊤ :=
  lt_top_iff_ne_top.2 fun e => (Finset.prod_pos fun i _ => g.corank_x_eq_pos (p i) i n).ne' (by rw [← excess_top_floor, e, excess_self₃])

variable {g} {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] (Λ : Limit 𝒰 (g.floor fun _ => R) α)

def Lies (S : Set (Fin 4)) (Y : α) : Prop := Y ∈ closure (Λ.lim '' {X | ∀ n, On (g.sites S n) (X n)})

theorem lies_lim {S} (o : ∀ n, On (g.sites S n) (X n)) : Lies Λ S (Λ.lim X) := subset_closure ⟨X, o, rfl⟩

variable (p : 0 < R)
include p

section
variable (S : Finset (Fin 4)) (o : ∀ n, On (g.sites S n) (X n)) (o' : ∀ n, On (g.sites S n) (Y n))
include o o'

theorem tendsto_legs : Tendsto (fun n => exc (X n) (Y n ⊔ S.sup (g.x · R n)) / ∏ i ∈ S, (1 - rk (g.x i R n))) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) := by
  refine (Λ.tendsto X Y).congr fun n => ?_
  rw [excess_top_floor, ← S.prod_mul_prod_compl, floor, ← S.union_compl, Finset.sup_union, ← sup_assoc,
    g.excess_sup_x_eq_mul_prod (o n) (Class.sup _ (o' n) (g.on_sup S _ n)) (fun _ => R) Sᶜ (by simp),
    mul_div_mul_right _ _ (Finset.prod_pos fun i _ => g.corank_x_eq_pos p i n).ne']

theorem tendsto_widths : Tendsto (fun n => (∏ i ∈ S, (g.leg n i).width) * exc (X n) (Y n ⊔ S.sup (g.x · R n)) / ∏ i ∈ S, g.μ (g.h n) i) 𝒰
    (𝓝 (R ^ S.card * exc (Λ.lim X) (Λ.lim Y))) := by
  refine ((tendsto_legs Λ p S o o').const_mul _).congr' ((eventually_all.2 (g.eventually_corank_x_eq p.le)).mono fun n e => ?_)
  simp only [e, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]; field_simp

omit p o o' in
private theorem le_of_small {f : I → ℝ} (t : Tendsto (fun n => f n / ∏ i ∈ S, g.μ (g.h n) i) 𝒰 (𝓝 a))
    (H : ∀ᶠ h in 𝓝 0, ∀ ε > 0, ∀ᶠ n in g.wider h, g.h n = h → f n ≤ r * ∏ i ∈ S, g.μ h i + ε) : a ≤ r := by
  have P n := S.prod_pos fun i _ => g.μ_pos n i
  refine le_of_forall_pos_le_add fun ε q => le_of_tendsto t (g.eventually (H.mono fun h H => ?_))
  filter_upwards [g.wider_h h, eventually_imp_distrib_left.2 (H (ε * ∏ i ∈ S, g.μ h i))]
  rintro n rfl H
  rw [div_le_iff₀ (P n), add_mul]; exact H (mul_pos q (P n)) rfl

theorem excess_lim_le (H : ∀ᶠ h in 𝓝 0, ∀ ε > 0, ∀ᶠ n in g.wider h, g.h n = h →
    (∏ i ∈ S, (g.leg n i).width) * exc (X n) (Y n) ≤ r * ∏ i ∈ S, g.μ h i + ε) : R ^ S.card * exc (Λ.lim X) (Λ.lim Y) ≤ r :=
  le_of_small S (tendsto_widths Λ p S o o') <| H.mono fun _ H ε q => (H ε q).mono fun n H e =>
    (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le_sup_left) (S.prod_nonneg fun i _ => (g.leg n i).width_pos.le)).trans (H e)

theorem le_pow_mul_excess_lim (H : ∀ᶠ h in 𝓝 0, ∀ ε > 0, ∀ᶠ n in g.wider h, g.h n = h →
    r * ∏ i ∈ S, g.μ h i - ε ≤ (∏ i ∈ S, (g.leg n i).width) * exc (X n) (Y n ⊔ S.sup (g.x · R n))) : r ≤ R ^ S.card * exc (Λ.lim X) (Λ.lim Y) := by
  have t := (tendsto_widths Λ p S o o').neg; simp only [← neg_div] at t
  exact neg_le_neg_iff.1 (le_of_small S t <| H.mono fun _ H ε q => (H ε q).mono fun n H e => by linarith [H e])

theorem lim_inf_legs : Λ.lim (fun n => X n ⊓ (Y n ⊔ S.sup (g.x · R n))) = Λ.lim X ⊓ Λ.lim Y := by
  have e := tendsto_nhds_unique (tendsto_legs Λ p S o o') <|
    (tendsto_legs Λ p S o fun n => Class.inf _ (o n) (Class.sup _ (o' n) (g.on_sup S (fun _ => R) n))).congr fun n => by
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 3; order
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (Λ.mono fun _ => inf_le_left)] at e
  exact eq_of_le_of_rk_le (le_inf (Λ.mono fun _ => inf_le_left)
    (Λ.le (.of_forall fun n => inf_le_of_right_le (sup_le_sup_left (Finset.sup_mono S.subset_univ) _)))) (by linarith)

end

theorem rk_lim_x (i) (m : a ∈ Icc 0 R) : rk (Λ.lim (g.x i a)) = 1 - a / R := by
  have := tendsto_nhds_unique (tendsto_legs Λ p {i} (fun _ => Class.top _) (g.on_x (i := i) (by simp) a)) (b := a / R) <| tendsto_nhds_of_eventually_eq <| by
    filter_upwards [g.eventually_corank_x_eq m.1 i, g.eventually_corank_x_eq p.le i] with n e e'
    have := g.μ_pos n i; have := (g.leg n i).width_pos
    simp [sup_eq_left.2 (g.x_anti i n m.2), excess_of_ge₂, e, e']; field_simp
  rw [Λ.lim_top, excess_of_ge₂ le_top, Λ.rk_top] at this; linarith

theorem isLegs : IsLegs (Lies Λ) := by
  have T (S : Finset (Fin 4)) {X} (o : ∀ n, On (g.sites S n) (X n)) :
      Tendsto (fun n => (1 - rk (X n ⊔ S.sup (g.x · R n))) / ∏ i ∈ S, (1 - rk (g.x i R n))) 𝒰 (𝓝 (1 - rk (Λ.lim X))) := by
    simpa [excess_of_ge₂, Λ.rk_top] using tendsto_legs Λ p S (fun _ => Class.top _) o
  have M {S T n} {X : (Ω n).Sub Unit} (o : On (g.sites S n) X) (l : S ⊆ T) : On (g.sites T n) X := On.mono o (biUnion_subset_biUnion_left l)
  refine ⟨Λ.rk_top, fun S => ⟨Λ.lim_bot ▸ lies_lim Λ (by simp), Λ.lim_top ▸ lies_lim Λ (by simp), fun a b => map_mem_closure₂ continuous_inf a b ?_,
    fun a b => map_mem_closure₂ continuous_sup a b ?_⟩, fun _ => isClosed_closure, fun a l => closure_mono (image_mono (by intro X o n; exact M (o n) l)) a,
    fun {S S' Y Z} a b d => ?_⟩
  · rintro _ ⟨X, o, rfl⟩ _ ⟨Y, o', rfl⟩
    lift S to Finset (Fin 4) using S.toFinite
    exact ⟨_, fun n => Class.inf _ (o n) (Class.sup _ (o' n) (g.on_sup S (fun _ => R) n)), lim_inf_legs Λ p S o o'⟩
  · rintro _ ⟨X, o, rfl⟩ _ ⟨Y, o', rfl⟩; exact ⟨_, fun n => Class.sup _ (o n) (o' n), Λ.lim_sup X Y⟩
  refine sub_eq_zero.1 (closure_singleton.subset (map_mem_closure₂ (f := fun Y Z : α => rk (Y ⊓ Z) - rk Y * rk Z) (by fun_prop) a b ?_))
  rintro _ ⟨X, o, rfl⟩ _ ⟨Y, o', rfl⟩
  lift S to Finset (Fin 4) using S.toFinite; lift S' to Finset (Fin 4) using S'.toFinite
  have := tendsto_nhds_unique ((T S o).mul (T S' o')) <|
    (T (S ∪ S') (X := fun n => X n ⊔ Y n) fun n => Class.sup _ (M (o n) (by simp)) (M (o' n) (by simp))).congr fun n => by
      rw [Finset.sup_union, sup_sup_sup_comm, Finset.prod_union (Finset.disjoint_coe.1 d), (On.indep (Class.sup _ (o n) (g.on_sup S (fun _ => R) n))
        (Class.sup _ (o' n) (g.on_sup S' (fun _ => R) n)) (g.disjoint_sites d n)).rk_sup, sub_sub_cancel, mul_div_mul_comm]
  rw [Λ.lim_sup] at this
  exact mem_singleton_of_eq (by linarith [rk_sup_add_inf (Λ.lim X) (Λ.lim Y)])

end GaussianFoundations.Moduli.Germ.Germs
