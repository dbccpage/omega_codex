import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.SpanApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda.Plane
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_mono₂ relLength_sup_le₂ relLength_triangle₂ relLength_map_le₂)

variable {F Ω P C 𝕌 ι κ ρ : Type} [OpField F] [OpField Ω] [OpField C] [OpField 𝕌] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
  {M : Y.Mod H} [Fintype ι] [Fintype κ] [Fintype ρ] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {𝒪 : Order Y.C F} {a : ι → Deg H}
  {b : κ → Deg H} {c : ρ → Deg H} {k : ι → ℕ} {l : κ → ℕ} {n : ρ → ℕ} (Φ : Up W.E →+* 𝕌) (E : ∀ r, T.Frame L 𝒪 (c r) (n r))

structure Jets (D : ℝ × ℝ) (u z : Up F) : Prop where
  mem : up φ u ∈ W.wide D
  lies : Lies T.reservedᶜ u
  poly : S.IsPoly D z
  eq {v} : 0 ≤ v → ∀ x, W.κ _ (W.act v (v + D) (up φ u) x) = z • W.κ v x

def Covers (𝒩 : T.Family L c) (Z : Submodule 𝕌ᵐᵒᵖ ((Σ r, Fin (n r)) → 𝕌)) : Prop := ∀ ε > 0, ∃ (𝒵 : _) (β : Type) (_ : Fintype β) (y : Matrix _ β (Up W.E)),
  W.Matches E 𝒵 (Mx.img y) ∧ xs Z (Mx.img (y.map Φ)) ≤ ε ∧ ∀ᶠ t : ℕ in atTop, xs (𝒵 (t, t)) (𝒩 (t, t)) ≤ ε * t ^ 2

theorem img_cols {K α β γ : Type} [OpField K] [Fintype β] [Fintype γ] (x : Matrix α β K) (y : Matrix α γ K) : Mx.img (fromCols x y) = Mx.img x ⊔ Mx.img y :=
  Vectors.range_sum fun _ => fromCols_mulVec ..

theorem img_product {K α β γ : Type} [OpField K] [Fintype β] [Fintype γ] (x : Matrix α β K) (y : Matrix β γ K) : Mx.img (x * y) = (Mx.img y).map (Mx.lin x) :=
  .trans (congrArg LinearMap.range (show Mx.lin (x * y) = Mx.lin x ∘ₗ Mx.lin y from LinearMap.ext fun _ => (mulVec_mulVec ..).symm)) (LinearMap.range_comp (Mx.lin y) (Mx.lin x))

theorem relLength_img_map_ringHom {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : C →+* 𝕌) (x : Matrix α β C) (y : Matrix α γ C) : xs (Mx.img (x.map f)) (Mx.img (y.map f)) = xs (Mx.img x) (Mx.img y) := by
  simp only [relLength_eq_mass_sup_sub, ← img_cols, ← fromCols_map, mass_img, FormsAsCovers.Summit.Weak.Action.rk_map]

theorem area_shift {D : ℝ × ℝ} (pos : 0 ≤ D) : Tendsto (fun t : ℕ => area (((t : ℝ), (t : ℝ)) + D) / t ^ 2) atTop (𝓝 1) := by
  have k := ((tendsto_const_div_atTop_nhds_zero_nat D.1).const_add 1).mul ((tendsto_const_div_atTop_nhds_zero_nat D.2).const_add 1)
  rw [add_zero, mul_one] at k
  refine k.congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
  dsimp [area]; rw [max_eq_left (add_nonneg t.cast_nonneg pos.1), max_eq_left (add_nonneg t.cast_nonneg pos.2)]; field_simp

variable {W Φ E} {𝒩 𝒦 : T.Family L c} {Z Z' : Submodule 𝕌ᵐᵒᵖ ((Σ r, Fin (n r)) → 𝕌)}

theorem Matches.diag {V} (h : W.Matches E 𝒩 V) (clears : T.Clears) : Tendsto (fun t : ℕ => mass (𝒩 (t, t)) / t ^ 2) atTop (𝓝 (mass V)) :=
  ((h.tendsto clears).comp tendsto_square).congr fun t => by simp [area, sq]

namespace Covers

theorem bot : W.Covers Φ E 𝒩 ⊥ := fun _ p => ⟨fun _ => ⊥, Unit, inferInstance, 0, by
  rw [show Mx.img (0 : Matrix _ Unit (Up W.E)) = ⊥ from bot_unique (by rintro _ ⟨v, rfl⟩; exact zero_mulVec v)]; exact .bot,
  (relLength_eq_zero_of_le bot_le).trans_le p.le, .of_forall fun _ => (relLength_eq_zero_of_le bot_le).trans_le (by positivity)⟩

theorem sup (x : W.Covers Φ E 𝒩 Z) (y : W.Covers Φ E 𝒩 Z') : W.Covers Φ E 𝒩 (Z ⊔ Z') := fun ε p => by
  obtain ⟨⟨𝒳, _, _, x, a, b, c⟩, 𝒴, _, _, y, u, v, w⟩ := And.intro (x _ (half_pos p)) (y _ (half_pos p))
  refine ⟨_, _, _, fromCols x y, img_cols x y ▸ a.sup u, ?_, (c.and w).mono fun t k => (relLength_sup_le₂ ..).trans (by linarith only [k.1, k.2])⟩
  rw [fromCols_map, img_cols]; exact relLength_sup_sup_le.trans (by linarith only [b, v])

theorem sum {γ : Type} (s : Finset γ) {Z : γ → _} (h : ∀ i, W.Covers Φ E 𝒩 (Z i)) : W.Covers Φ E 𝒩 (s.sup Z) := Finset.sup_induction bot (fun _ x _ => x.sup) fun i _ => h i

theorem of_near (h : ∀ ε > 0, ∃ Z', W.Covers Φ E 𝒩 Z' ∧ xs Z Z' ≤ ε) : W.Covers Φ E 𝒩 Z := fun ε p => by
  obtain ⟨Z', h, le⟩ := h _ (half_pos p)
  obtain ⟨𝒳, _, _, x, a, b, c⟩ := h _ (half_pos p)
  exact ⟨𝒳, _, _, x, a, (relLength_triangle₂ _ Z' _).trans (by linarith only [le, b]), c.mono fun _ k => k.trans (by gcongr; exact half_le_self p.le)⟩

theorem anti (h : W.Covers Φ E 𝒩 Z') (le : Z ≤ Z') : W.Covers Φ E 𝒩 Z := of_near fun _ p => ⟨_, h, (relLength_eq_zero_of_le le).trans_le p.le⟩

theorem mono (h : W.Covers Φ E 𝒩 Z) (null : Tendsto (fun t : ℕ => xs (𝒩 (t, t)) (𝒦 (t, t)) / t ^ 2) atTop (𝓝 0)) : W.Covers Φ E 𝒦 Z := fun ε p => by
  obtain ⟨𝒳, _, _, x, a, b, c⟩ := h _ (half_pos p)
  refine ⟨𝒳, _, _, x, a, b.trans (half_le_self p.le), ?_⟩
  filter_upwards [c, null.eventually_le_const (half_pos p), eventually_gt_atTop 0] with t c k z
  rw [div_le_iff₀ (by positivity)] at k
  exact (relLength_triangle₂ _ (𝒩 _) _).trans (by linarith only [c, k])

end Covers

variable (A : ∀ i, T.Sited L 𝒪 (a i) (k i)) (B : ∀ j, T.Frame L 𝒪 (b j) (l j)) (f : ∀ j i, T.Maps M (a i) (b j)) {u z : κ → ι → Up F} {D : ℝ × ℝ}

variable (L z D) in
def trueSystem (v : ℝ × ℝ) : (∀ i, L.mod.obj (a i + T.deg (v + 1))) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, L.mod.obj (b j + T.deg (v + D + 1)) :=
  .pi fun j => ∑ i, (f j i).lim L _ ∘ₗ Free.act L _ _ (up T.ι (z j i)) ∘ₗ .proj i

variable (u) in
def genericSystem : Matrix (Σ j, Fin (l j)) (Σ i, Fin (k i)) (Up F) := .of fun r c => mat (A c.1).1 (B r.1) (f r.1 c.1) r.2 c.2 * u r.1 c.1

variable (clears : T.Clears) (pos : 0 ≤ D) (jets : ∀ j i, W.Jets D (u j i) (z j i))
include clears pos jets

set_option maxHeartbeats 800000 in
theorem tendsto_trueSystem (p : W.Vectors M a) (plain : ∀ i g, T.IsPlain (p.e i g)) {w} (w0 : 0 ≤ w) (mem : ∀ r c, up W.ψ (p.y r c) ∈ W.wide w) :
    Tendsto (fun v => mass ((p.lin L w v).range.map (trueSystem L f z D v)) / area (v + D)) atTop (𝓝 (mass (Mx.img (W.lift (genericSystem A B f u) * p.val (A · |>.1))))) := by
  have val (x) : up W.ψ (up W.j x) = up φ x := W.up_comp x
  have wide (j i r c) : up W.ψ (up W.j (u j i) * p.y r c) ∈ W.wide (D + w) := by rw [map_mul, val]; exact W.mul (jets j i).mem (mem r c)
  let q : W.Vectors M b := ⟨Σ _ : ι, p.γ, p.β, fun j g => (p.e g.1 g.2).map (f j g.1), .of fun r c => up W.j (u r.1 r.2.1) * p.y r.2 c,
    fun _ _ => (eventually_ge_atTop _).mono fun _ l => W.mono l (wide ..)⟩
  rw [show W.lift (genericSystem A B f u) * p.val (A · |>.1) = q.val B from Matrix.ext fun r c => by
    simp only [q, Vectors.val, mul_apply, of_apply, Matrix.map_apply, genericSystem, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← mat_G (A i).1, mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun t _ => ?_)
    simp only [map_mul, mul_assoc]
    exact congrArg _ (((Apart.commute ⟨_, (A i).lies ((plain i g).isOdd (L := L)) t, (jets r.1 i).lies⟩).map (up W.j)).left_comm _).symm]
  refine (((q.matches B (add_nonneg pos w0) fun _ _ => wide ..).tendsto clears).comp (tendsto_atTop_add_const_right _ D tendsto_id)).congr' ((eventually_ge_atTop 0).mono fun v v0 => ?_)
  suffices ∀ t, t = v - w → (LinearMap.pi fun j => ∑ g, ∑ c, W.Ψ L (q.e j g) (v + D) ∘ₗ W.act t (v + D) (up W.ψ (q.y ⟨j, g⟩ c)) ∘ₗ .proj (φ := fun _ : p.β => W.Γ t) c).range =
      (p.lin L w v).range.map (trueSystem L f z D v) from
    congrArg (mass · / _) (.trans (congrArg _ (LinearMap.ext fun x => funext fun j => (Vectors.lin_apply ..).trans (by simp; rfl))) (this (v + D - (D + w)) (by abel)))
  rintro _ rfl
  refine .trans (congrArg _ (LinearMap.ext fun x => funext fun j => ?_)) (LinearMap.range_comp ..)
  simp only [trueSystem, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Vectors.lin_apply, map_sum]
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => ?_)
  erw [p.lin_apply (L := L) x i]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨ξ, good, e⟩ := plain i g
  simp only [q, of_apply, map_mul, val]
  rw [← W.act_act (v := v) (by rw [sub_sub_cancel]; exact mem ..) (by rw [add_sub_cancel_left]; exact (jets j i).mem)]
  generalize W.act (v - w) v _ (x c) = y
  have high := W.κ_mem (add_nonneg v0 pos) (W.act v (v + D) (up φ (u j i)) y)
  rw [(jets j i).eq v0] at high
  rw [W.Ψ_apply L _ (add_nonneg v0 pos), W.Ψ_apply L _ v0, (jets j i).eq v0]
  first | rw [← e] | rw [e]
  rw [π_plain, ← T.π_act L good (T.poly_mem pos (jets j i).poly) (add_right_comm ..).le (W.κ_mem v0 y) high]
  exact (Maps.lim_trans ..).trans (congrArg _ (Maps.lim_id ..))

variable {j : C →+* Up W.E} (bounds : W.Bounds j) (gen : ∀ i, T.Generates L (a i)) (out : ∀ r i, T.Maps M (a i) (c r))
include bounds gen

set_option maxHeartbeats 800000 in
theorem covers_vector {x : (Σ i, Fin (k i)) → C} (fix : ∀ i, W.lift (A i).one *ᵥ (j ∘ (x ⟨i, ·⟩)) = j ∘ (x ⟨i, ·⟩)) (null : W.lift (genericSystem A B f u) *ᵥ (j ∘ x) = 0) :
    W.Covers Φ E (fun v => (trueSystem L f z D v).ker.map (push L out _)) (Mx.img ((W.lift (pushMat (A · |>.1) E out) * replicateCol Unit (j ∘ x)).map Φ)) := fun ε ε0 => by
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 (Fintype.card (Σ i, Fin (k i)))
  obtain ⟨p, t, y, plain, eq, unit, near⟩ := bounds.exists_vector (A · |>.1) gen fix δ0
  have close : Close (Fintype.card (Σ i, Fin (k i)) * δ) (Mx.img (replicateCol Unit (j ∘ x))) (Mx.img (p.val (A · |>.1))) := by
    obtain ⟨u, e⟩ := unit.map j
    rw [eq]
    convert (Prime.close_columns (fun r => j (x r * t)) (j ∘ y)).mono (s := Fintype.card (Σ i, Fin (k i)) * δ) ((Finset.sum_le_card_nsmul _ _ δ fun r _ => by
      simpa only [Function.comp, ← map_sub, norm_hom] using near r).trans (nsmul_eq_mul ..).le) using 1
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨w, rfl⟩
    exacts [⟨fun _ => u⁻¹ * w (), by ext; simp [mulVec, dotProduct, ← e, mul_assoc]⟩, ⟨fun _ => u * w (), by ext; simp [mulVec, dotProduct, e, mul_assoc]⟩]
  obtain ⟨w, w0, mem⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun r => eventually_all.2 (p.mem r))).exists
  refine ⟨_, _, inferInstance, W.lift (pushMat (A · |>.1) E out) * p.val (A · |>.1), by rw [img_product]; exact (p.matches _ w0 mem).map E out, ?_, ?_⟩
  · rw [relLength_img_map_ringHom, img_product, img_product]; exact (relLength_map_le₂ ..).trans (close.1.trans lt.le)
  have small : mass (Mx.img (W.lift (genericSystem A B f u) * p.val (A · |>.1))) * 1 < ε := by
    rw [mul_one, img_product]
    refine lt_of_le_of_lt (le_trans (relLength_mono₂ le_rfl ?_) ((relLength_map_le₂ ..).trans close.2)) lt
    rw [← img_product, ← replicateCol_mulVec, null]; rintro _ ⟨v, rfl⟩; exact zero_mulVec v
  filter_upwards [(((tendsto_trueSystem A B f clears pos jets p plain w0 mem).comp tendsto_square).mul (area_shift pos)).eventually_le_const small, eventually_gt_atTop 0] with t le t0
  have : 0 < area (((t : ℝ), (t : ℝ)) + D) := mul_pos (lt_max_of_lt_left (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 t0) pos.1)) (lt_max_of_lt_left (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 t0) pos.2))
  rw [Function.comp_apply, div_mul_div_cancel₀ this.ne', div_le_iff₀ (by positivity), mass, Rk.map_bot] at le
  exact (relLength_map_le₂ ..).trans le

set_option maxHeartbeats 800000 in
theorem covers_solution (low : ∀ r c, up W.j (genericSystem A B f u r c) ∈ j.range) (one : ∀ i r c, up W.j ((A i).one r c) ∈ j.range) {v} (null : (W.lift (genericSystem A B f u)).map Φ *ᵥ v = 0)
    (fix : ∀ i, (W.lift (A i).one).map Φ *ᵥ (v ⟨i, ·⟩) = (v ⟨i, ·⟩)) :
    W.Covers Φ E (fun v => (trueSystem L f z D v).ker.map (push L out _)) (𝕌ᵐᵒᵖ ∙ (W.lift (pushMat (A · |>.1) E out)).map Φ *ᵥ v) := by
  classical
  choose x low using low; choose e one using one
  obtain ⟨m, key⟩ : ∃ m : Matrix (_ ⊕ _) _ C, ∀ {K : Type} [Ring K] (g : Up W.E →+* K) v, m.map (g.comp j) *ᵥ v = 0 ↔
      (W.lift (genericSystem A B f u)).map g *ᵥ v = 0 ∧ ∀ i, (W.lift (A i).one).map g *ᵥ (v ⟨i, ·⟩) = (v ⟨i, ·⟩) := ⟨fromRows (.of x) (blockDiagonal' (.of <| e ·) - 1), fun g v => by
    rw [fromRows_map, fromRows_mulVec, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec, one_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero]
    refine and_congr (by rw [show (Matrix.of x).map (g.comp j) = _ from Matrix.ext fun r c => congrArg g (low r c)]; rfl) ?_
    simp only [funext_iff, Sigma.forall, mulVec, dotProduct, Fintype.sum_sigma]
    exact forall₂_congr fun i r => by rw [Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp [one]⟩
  obtain ⟨g, inv⟩ := Prime.Inner.exists_inverse m
  have zero : m * (1 - g * m) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, inv, Matrix.mul_one, sub_self]
  have back : (1 - g * m).map (Φ.comp j) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, ← mulVec_mulVec, (key Φ v).2 ⟨null, fix⟩]; simp
  generalize 1 - g * m = y at zero back
  have sol (c) := (key (.id _) (j ∘ (y · c))).1 (funext fun r => (RingHom.map_mulVec j ..).symm.trans ((congrArg j (congrFun₂ zero r c)).trans (map_zero j)))
  refine (Covers.sum .univ fun c => covers_vector (Φ := Φ) (E := E) A B f clears pos jets bounds gen out (x := (y · c)) (sol c).2 (sol c).1).anti ((Submodule.span_singleton_le_iff_mem ..).2 ?_)
  rw [← back, mulVec_mulVec, ← Finset.univ_sum_single v, mulVec_sum, Finset.sup_univ_eq_iSup]
  exact sum_mem fun c _ => Submodule.mem_iSup_of_mem c ⟨fun _ => v c, funext fun r => by rw [mulVec_single]; simp [mulVec, dotProduct, mul_apply]⟩

end FormsAsCovers.Summit.Prime.Yoneda.Plane
