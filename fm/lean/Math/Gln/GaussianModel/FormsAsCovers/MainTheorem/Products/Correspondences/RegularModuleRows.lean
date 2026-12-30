import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.DiagramLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Model.Over Transport.Seeds
open Tests.Filtration (of_add value_mem of_value)
open Rate.Seed (dim dim_mono dim_map dim_nonneg dim_pi)

variable {P : Type} [Divisors P] {d n₀ e : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b g h v : Deg H} {x θ m ω : ℝ}

def Cv (a : Deg H) : Prop := IsConvex a.1

theorem Cv.zero : Cv (0 : Deg H) := (convex P).Convex.zero_mem
theorem Cv.add (p : Cv a) (q : Cv b) : Cv (a + b) := Divisors.add_mem p q
theorem Cv.smul (p : Cv a) (x : ℝ) (z : 0 ≤ x := by first | positivity | linarith) : Cv (x • a) := Divisors.smul_mem z p
theorem Cv.nsmul (p : Cv a) (n : ℕ) : Cv (n • a) := (convex P).Convex.nsmul_mem p n
theorem Cv.is (p : Cv a) (e : a = b := by module) : Cv b := e ▸ p

theorem _root_.FormsAsCovers.Summit.Products.IsPoly.cv : IsPoly X n₀ e a → Cv a
  | ⟨s, h, _, e⟩ => Eq.subst (motive := IsConvex) (funext e).symm (X.isConvex (n := n₀) ⟨s, h, rfl⟩)

theorem mem_of_exact {G B S R : Type} [AddCommGroup G] [DecidableEq G] [_root_.Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [_root_.Ring R]
    {𝔸 : Axes 𝒜 d} {N : GrMod 𝒜 (ModuleCat.{0} R)} {g a b : G} (ex : Model.IsExactAt 𝔸 N g) (p : g + d • 𝔸.h = a) (q : g + (d + 1) • 𝔸.h = b) (v) :
    v ∈ ⨆ i, (N.act a b (𝔸.x i)).hom.range := by
  classical
  obtain rfl : g + #(univ : Finset (Fin (d + 1))) • 𝔸.h = b := by simpa
  obtain ⟨w, e⟩ := (ex (Pi.single .univ v)).1 <| funext fun S => (Model.koszul_apply ..).trans <| sum_eq_zero fun i _ => by
    rw [Pi.single_eq_of_ne fun e => by simpa using congrArg (i ∈ ·) e, map_zero, smul_zero]
  replace e := congrFun e .univ
  rw [Model.koszul_apply, Pi.single_eq_same] at e
  refine e ▸ Submodule.sum_mem_iSup fun i => zsmul_mem ?_ _
  obtain rfl : g + #(univ.erase i) • 𝔸.h = a := by simpa
  exact LinearMap.mem_range_self ..

set_option backward.isDefEq.respectTransparency false in
theorem exists_generators (reg : Model.Over.IsRegular M) (c : Cv g) (low : Cv (a - d • g)) (e : a + g = b) :
    ∃ y : Fin (d + 1) → Y.Ring, (∀ i, y i ∈ Y.all.sec g) ∧ ⊤ ≤ ⨆ i, (mul M a b (y i)).hom.range := by
  let G : (convex P).Convex := ⟨g, c⟩
  let f := Y.again.map (H := G) (H' := H) g.2
  have mem i : Y.all.value ((Y.all.axes G).x i) ∈ Y.all.sec g := value_mem ((Y.all.axes G).mem i)
  have := mem_of_exact (Model.isExactAt_of_good (𝔸 := Y.all.axes G) (M := f.res (M.twist (a - d • g))) (g := 0) c
    (fun _ => (Y.again.isProper g.2).good fun _ k => Axes.good_twist.2 (reg _ (Divisors.add_mem k low))) (zero_mem _)) rfl rfl
  have step : 0 + (d + 1) • (Y.all.axes G).h - (0 + d • (Y.all.axes G).h) = (Y.all.axes G).h := by module
  have act i := f.res_act (M.twist (a - d • g)) (a := 0 + d • (Y.all.axes G).h) (b := 0 + (d + 1) • (Y.all.axes G).h) (s := Y.all.value ((Y.all.axes G).x i))
    (by rw [step]; exact mem i)
  refine ⟨fun i => f.ring (Y.all.value ((Y.all.axes G).x i)), fun i => f.mem (g := (Y.all.axes G).h) (mem i), ?_⟩
  suffices ∀ a' b', 0 + d • g + (a - d • g) = a' → 0 + (d + 1) • g + (a - d • g) = b' → ⊤ ≤ ⨆ i, (mul M a' b' (f.ring (Y.all.value ((Y.all.axes G).x i)))).hom.range from
    this a b (by module) (by rw [← e]; module)
  rintro _ _ rfl rfl v -
  refine iSup_mono (fun i => le_of_eq (congrArg (·.hom.range) (.trans ?_ ((act i).trans ?_)))) (this v)
  · rw [step, of_value ((Y.all.axes G).mem i)]
  · rw [mul, add_sub_add_right_eq_sub]; rfl

theorem generates (reg : Model.Over.IsRegular M) (c : Cv g) (low : Cv (a - d • g)) (n : ℕ) (e : a + n • g = b) {U : Submodule Y.Cᵐᵒᵖ (M.obj b)}
    (h : ∀ s ∈ Y.all.sec ↑(b - a), ∀ v, mul M a b s v ∈ U) : ⊤ ≤ U := by
  induction n generalizing b with
  | zero =>
    obtain rfl : a = b := by simpa using e
    exact fun v _ => by simpa [mul, Tests.Filtration.of_one] using h 1 (Y.all.one_mem_sub a) v
  | succ n ih =>
    obtain ⟨y, m, l⟩ := exists_generators (a := a + n • g) (b := b) reg c (low.add (c.nsmul n)).is (by rw [← e]; module)
    replace m i : y i ∈ Y.all.sec ↑(b - (a + n • g)) := sec_congr (m i) (by rw [← e]; module)
    exact l.trans (iSup_le fun i => LinearMap.range_le_iff_comap.2 (top_unique (ih rfl fun s k v =>
      Submodule.mem_comap.2 ((Model.Over.mul_mul k (m i) v).symm ▸ h _ (Y.all.mul_mem_sub k (m i)) v))))

variable (X n₀ e) in
set_option maxHeartbeats 1000000 in
theorem exists_monomials {τ : ℝ} (pos : 0 < τ) : ∃ K : ℕ, ∀ {H : (convex P).Convex} {U w : Deg H}, IsPoly X n₀ e U → Cv (w - τ • U) → ∃ Φ : Finset (X.E n₀), #Φ ≤ K ∧
    (∀ φ ∈ Φ, ∀ p, X.val n₀ p φ ≤ U.1 p) ∧ ∀ {Y : X.Over} {F : Y.Mod H}, Model.Over.IsRegular F → ∀ {V : Submodule Y.Cᵐᵒᵖ (F.obj (w + U))},
      (∀ φ ∈ Φ, ∀ v, mul F w (w + U) (scalar Y φ) v ∈ V) → ⊤ ≤ V := by
  classical
  have small (c : ℝ) {y : ℝ} (p : 0 < y) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const p
  obtain ⟨N, N0, one, two, three⟩ := ((Filter.eventually_gt_atTop 0).and ((small d one_half_pos).and ((small d (y := τ / 4) (by positivity)).and (small (e * d) (half_pos pos))))).exists
  refine ⟨(N + 1) ^ e, fun {H U w} poly low => ?_⟩
  have cU := poly.cv
  obtain ⟨s, ne, few, eq⟩ := poly
  have : NeZero #s := ⟨ne.card_pos.ne'⟩
  let ψ (i : Fin #s) := (N : ℚ)⁻¹ • (s.equivFin.symm i).1
  have val i p : X.val n₀ p (ψ i) = (N : ℝ)⁻¹ * X.val n₀ p (s.equivFin.symm i) := by simp [ψ, map_rat_smul, Rat.smul_def]
  have le i p : X.val n₀ p (ψ i) ≤ (N : ℝ)⁻¹ * U.1 p := by rw [val, eq]; gcongr; exact le_sup' _ (coe_mem _)
  have sup : (univ.sup' univ_nonempty fun i => (X.val n₀ · (ψ i))) = ((N : ℝ)⁻¹ • U).1 := le_antisymm (sup'_le _ _ fun i _ => le i) fun p => by
    obtain ⟨φ, m, e⟩ := s.exists_mem_eq_sup' ne (X.val n₀ p)
    rw [Finset.sup'_apply]; exact le_sup'_of_le _ (mem_univ (s.equivFin ⟨φ, m⟩)) (by simp [val, eq, e])
  refine ⟨{a ∈ Fintype.piFinset fun _ : Fin #s => range (N + 1) | ∑ i, a i = N}.image fun a => ∑ i, a i • ψ i,
    card_image_le.trans ((card_filter_le ..).trans (by simpa using Nat.pow_le_pow_right N.succ_pos few)), ?_⟩
  refine (and_iff_left_of_imp fun deg Y F reg V h => ?_).2 (forall_mem_image.2 fun a m p => ?_)
  swap
  · simp only [map_sum, map_nsmul]; grw [le, ← sum_smul, (mem_filter.1 m).2, nsmul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  have cw : Cv w := (low.add (cU.smul τ)).is
  have fit : (#s * d / N : ℝ) ≤ τ / 2 := le_trans (by gcongr) three
  have gen := sec_le_closure (Y := Y) (R := ((1 / 2 : ℝ) • w - (#s * d / N : ℝ) • U).1) ψ ((low.smul (1 / 2)).add (cU.smul (τ / 2 - #s * d / N))).is N
  simp only [sup, ← Submodule.coe_smul_of_tower, ← Submodule.coe_add] at gen
  rw [show (1 / 2 : ℝ) • w - (#s * d / N : ℝ) • U + (#s * d + N) • (N : ℝ)⁻¹ • U = w + U - (1 / 2 : ℝ) • w by match_scalars <;> field_simp <;> ring,
    show (1 / 2 : ℝ) • w - (#s * d / N : ℝ) • U + (#s * d) • (N : ℝ)⁻¹ • U = w - (1 / 2 : ℝ) • w by module] at gen
  refine generates (a := (1 / 2 : ℝ) • w) reg (((cw.smul (1 / 2)).add cU).smul (N : ℝ)⁻¹)
    ((low.smul ((1 - d / N) / 2)).add (cU.smul ((1 - d / N) * τ / 2 - d / N) (by nlinarith))).is N (by match_scalars <;> field_simp; ring) fun t m v => ?_
  let f : Y.all.sec ↑(w + U - (1 / 2 : ℝ) • w) →+ F.obj (w + U) := .mk' (fun s => mul F _ _ s.1 v) fun s t => by simp only [mul, AddSubgroup.coe_add, of_add s.2 t.2]; simp
  obtain ⟨_, k, rfl⟩ := (AddSubgroup.closure_le ((V.toAddSubgroup.comap f).map (AddSubgroup.subtype _))).2 (by
    rintro _ ⟨u, m, _, ⟨_, ⟨a, sum, rfl⟩, rfl⟩, rfl⟩
    have mem := mem_image_of_mem (fun a : Fin #s → ℕ => ∑ i, a i • ψ i) (s := {a ∈ Fintype.piFinset fun _ => range (N + 1) | ∑ i, a i = N})
      (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 ((single_le_sum (by simp) (mem_univ i)).trans_eq sum), sum⟩)
    have k : scalar Y (∑ i, a i • ψ i) ∈ Y.all.sec ↑(w + U - w) := sec_congr (scalar_mem Y (deg _ mem))
    exact ⟨⟨_, Y.all.mul_mem_sub m k⟩, Eq.subst (motive := (· ∈ V)) (Model.Over.mul_mul m k v) (h _ mem _), commute_scalar ..⟩) (gen m)
  exact k

section
variable [∀ a, IsLat Y.C (M.obj a)] (reg : Model.Over.IsRegular M)
include reg

theorem corank_le (c : Cv g) (low : Cv (a - d • g)) (e : a + g = b) {U : Submodule Y.Cᵐᵒᵖ (M.obj a)} {V : Submodule Y.Cᵐᵒᵖ (M.obj b)}
    (h : ∀ s ∈ Y.all.sec g, U ≤ V.comap (mul M a b s).hom) : Model.dim M b - dim V ⊥ ≤ (d + 1) * (Model.dim M a - dim U ⊥) := by
  obtain ⟨y, m, l⟩ := exists_generators reg c low e
  refine (dim_eq_sub le_top).ge.trans ((dim_mono (l.trans (sup_univ_eq_iSup _).ge) le_rfl).trans ((dim_finsetSup_le ..).trans
    ((sum_le_card_nsmul _ _ (Model.dim M a - dim U ⊥) fun i _ => ?_).trans_eq (by simp))))
  rw [← Submodule.map_top]; exact (Rate.Seed.dim_map_le (h _ (m i)) ⊤).trans_eq (dim_eq_sub le_top)

theorem defect_le (c : Cv a) (k : Cv (b - a)) {U : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a)} {V : Submodule Y.Cᵐᵒᵖ (Bool → M.obj b)}
    (h : ∀ s ∈ Y.all.sec ↑(b - a), U ≤ V.comap ((mul M a b s).hom.compLeft Bool)) : defect U ≤ (d + 1) * defect V := by
  obtain ⟨y, e, z⟩ := (Y.all.cox H).sections (g := b - a) k
  have mem j := e j ▸ (y j).mem
  refine (dim_le_of_injective (f := .pi fun j => (M.act a b (y j).x).hom.compLeft Bool) (U' := .pi .univ fun _ => V ⊓ (LinearMap.proj true).ker)
    (fun v w e => funext fun i => Model.injective_of_noZero (reg.ray c) mem z (funext fun j => congrFun₂ e j i)) fun v m j _ => ?_).trans_eq ?_
  · obtain ⟨s, k, e⟩ := Tests.Filtration.exists_of (mem j)
    rw [LinearMap.pi_apply, ← e]; exact ⟨h s k m.1, (congrArg (M.act a b _) m.2).trans (map_zero _)⟩
  · rw [← Submodule.pi_univ_bot, dim_pi]; simp [defect]

end

theorem _root_.FormsAsCovers.Summit.Products.IsSlim.loss [∀ a, IsLat Y.C (M.obj a)] (k : IsSlim M h θ m ω) (p : Cv a ∧ Cv (2 • h - a)) (q : Cv v ∧ Cv (θ • h - v)) {s}
    (mem : s ∈ Y.all.sec v) (u : IsUnit s) (e : a + v = b := by module) : Model.Over.loss M a b s ≤ ω :=
  e ▸ (loss_le_thin (length_obj_ne_top_of_isLat M _) (length_obj_ne_top_of_isLat M _) mem u).trans (k.thin p.1 p.2 q.1 q.2)

theorem _root_.FormsAsCovers.Summit.Products.IsSlim.like [∀ a, IsLat Y.C (M.obj a)] {M' : Y'.Mod H} [∀ a, IsLat Y'.C (M'.obj a)] (k : IsSlim M h θ m ω)
    (am : Transport.IsAmple (X.self.all.rich H) h) (pos : 0 < θ) (size : ∀ {a : Deg H}, IsConvex a.1 → Model.dim M' a = Model.dim M a)
    (ker : ∀ {a v : Deg H} {r δ : ℝ}, IsConvex a.1 → IsConvex v.1 → 0 < δ → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r) : IsSlim M' h (θ / 2) m (3 * ω) := by
  refine ⟨fun p q => (size p).trans_le (k.size p q), fun {a v} (p : Cv _) q (r : Cv _) (s : Cv _) => ?_⟩
  obtain ⟨c, z, (le : Cv (h - c • (convex P).polar H))⟩ := am
  have cH : Cv ((convex P).polar H) := H.2
  obtain ⟨x, mem, u⟩ := Y.exists_central r
  have one := (abs_le.1 (le_reach (k.loss ⟨p, q⟩ ⟨r, ((s.add (le.smul (θ / 2))).add (cH.smul (θ / 2 * c))).is⟩ mem u rfl)).2.2).1
  have two := (kernels_iff (length_obj_ne_top_of_isLat M' _) (length_obj_ne_top_of_isLat M' _) r).1 (ker (δ := θ / 2 * c) p r (by positivity) fun x mem u =>
    (le_reach (k.loss ⟨p, q⟩ ⟨r.add (cH.smul (θ / 2 * c)), (s.add (le.smul (θ / 2))).is⟩ mem u rfl)).1)
  linarith [size p, size (p.add r)]

end FormsAsCovers.Summit.Products.Roofs
