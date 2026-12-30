import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.ClosedForms

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

noncomputable section

variable {P κ : Type} [Fintype κ] {Y : Space P} {n m l : ℕ} {F : Setup Y} {A : Norm.Atlas n F.toFibre} {z τ W D v : P → ℝ} {u : κ → P → ℝ}
  {π : Patches P} {a : ℕ → ℝ} {K L ε : ℝ}

variable (Y z W L) in
def shallow : Ideal (Poly P) := ⨅ G : {G : P → ℝ // ∀ p, 0 < G p → 0 < W p → L * z p ≤ W p}, Y.null G

theorem X_mem_shallow (d : v ∈ Y.Div) (h : ∀ p, (0 < W p → L * z p ≤ W p) → v p = 0) : X v ∈ shallow Y z W L :=
  Ideal.mem_iInf.2 fun G => cls_eq_zero.1 ((Space.cls_congr (v := 0) fun p q => h p (G.2 p q)).trans Space.cls_zero)

omit [Fintype κ] in
theorem Tidy.trim_zero (t : Tidy F τ W D u π a) {p} (h : 0 < W p → (2 * l + 4) * F.z p ≤ W p) : trim F.z W D l p = 0 :=
  le_antisymm ((le_or_gt (W p) 0).elim (fun x => (min_le_left ..).trans ((t.le p).trans (max_le x le_rfl)))
    fun x => (min_le_right ..).trans (max_le (sub_nonpos.2 (h x)) le_rfl)) (t.trim_nonneg l p)

namespace Expansion
variable (E : Expansion A m τ W D u π) (t : Tidy F τ W D u π a)
include t

theorem exists_green (l : ℕ) (pε : 0 < ε) (one : ε ≤ 1) : ∃ ζ ∈ F.polys, ζ ∈ shallow Y F.z W (2 * l + 4) ∧ Sloped F K (W ⊔ 0) ζ ((E.B + 1) * rate F ^ (m + 1) + 2) ∧
    (∀ U, A.Escapes F.z U → F.cls (F.near F.z U) ζ = 0) ∧ ∃ (G : List (Term F (m + 1))) (w : _), ζ = poly (E.d l) G ∧
      ∀ x ∈ A.points W, A.Presents x G w ∧ A.JetLE x (m + 1) (E.η x - jet w x) ε := by
  obtain ⟨w, piece, close⟩ := E.limit ε pε
  obtain ⟨G, vanish, present⟩ := piece.exists_green
  have := E.nonneg; have := rate_pos (F := F)
  refine ⟨poly (E.d l) G, poly_mem _ _, list_sum_mem (List.forall_mem_map.2 fun b _ => Ideal.mul_mem_right _ _ ?_), ?_, fun U esc => ?_,
    G, w, rfl, fun x mem => ⟨present x, close x mem⟩⟩
  · exact X_mem_shallow (tame_div (E.d l * b.f).2.one) fun p h => by rw [Subalgebra.coe_mul, ← mul_assoc, E.d_eq]; simp [t.trim_zero h]
  · have le : F.z * (E.d l).1 ≤ W ⊔ 0 := (E.d_eq l).trans_le (inf_le_left.trans t.le)
    rw [poly, ← Fin.sum_univ_fun_getElem]
    refine sloped_of_frozen (E.d_eq l ▸ t.trim_nonneg l) le (sup_div t.div (zero_mem _)) _ (fun _ => prod_mem fun _ _ => X_mem (Subtype.prop _)) (by positivity) fun U on => ?_
    obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) (Z := W) (on.mono fun p q => by simpa using (mul_pos q.1 q.2).trans_le (le p))
    · have z := on.mono fun _ => And.left
      rw [sum_eq_zero fun k _ => ?_, map_zero, norm_zero]
      · positivity
      rw [tendsto_nhds_unique (((tendsto_value U _).congr' (vanish _ (G.getElem_mem k.2) U ⟨z, esc.2⟩)).mono_left (le_near z)) tendsto_const_nhds]
      exact zero_smul ℝ _
    rw [Fin.sum_univ_fun_getElem G fun a => value U a.f • ∏ i, (X (a.u i).1 : Poly P)]
    exact norm_frozen conv mem.1 (on.mono fun _ => And.left) (present x) (by simpa [jet] using (E.bounded x mem).sub ((close x mem).val.of_le one))
  · rw [cls_poly]
    exact List.sum_eq_zero (List.forall_mem_map.2 fun b mem => by rw [co_congr (g := 0) ((vanish b mem U esc).mono fun p e => by simp [e]), map_zero, zero_mul])

omit E t in
def correction (l N : ℕ) (G : List (Term F (m + 1))) : Poly P := poly (E.d l) G + ∑ i ∈ range N, π.c i • (X (E.gap i l) * π.Θ i)

variable {N : ℕ} {G : List (Term F (m + 1))} {U : Ultrafilter P} {S C : ℝ} {w : Point n → ExteriorFockSpace (Idx n)} {x : Point n}

theorem cls_correction (top : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) : F.cls (F.near F.z U) (E.correction l N G + π.upto D N) =
    F.cls (F.near F.z U) (poly (E.d l) G) + ∑ i ∈ range N, π.c i • (F.co (F.near F.z U) (E.d l * E.f i) * F.cls (F.near F.z U) (π.Θ i)) := by
  simp only [correction, Patches.upto, map_add, map_sum, map_smul, ← E.gap_add t top, smul_add, sum_add_distrib, add_assoc]

omit t in
theorem co_off {i} (h : ∀ᶠ p in F.near F.z U, (E.f i).1 p = 0 ∧ π.e i p = 0) : F.co (F.near F.z U) (E.d l * E.f i) = 0 := by
  rw [co_congr (g := 0) (h.mono fun p e => by simp [e]), map_zero]

variable (total : ∑ i ∈ range N, |π.c i| * (π.r i * a i) ≤ S)
include total

omit E [Fintype κ] in
theorem sum_le : ∑ i ∈ range N, |π.c i| * a i ≤ S := total.trans' (sum_le_sum fun i _ =>
  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (t.bounded i).nonneg (t.one_le i)) (abs_nonneg _))

theorem sloped (h : Sloped F K (W ⊔ 0) (poly (E.d l) G) C) : Sloped F K (W ⊔ 0) (E.correction l N G + π.upto D N) (C + 2 * S + 1 * S) := by
  have slope {v : ℕ → P → ℝ} {c} (pc : 0 < c) (d : ∀ i, v i ∈ F.Tame) (le : ∀ i p, |v i p| ≤ c * D p) :
      Sloped F K (W ⊔ 0) (∑ i ∈ range N, π.c i • (X (v i) * π.Θ i)) (c * S) :=
    (Sloped.sum (fun i => ((t.bounded i).sloped le_sup_right (tame_div (d i)) pc fun p => by grw [le, t.le p]).smul (π.c i)) _).mono (by
      grw [← sum_le t total, mul_sum]; exact sum_le_sum fun i _ => (mul_left_comm ..).le)
  have cut {v : P → ℝ} (n : 0 ≤ v) i p : |(π.w i * (v ⊓ π.e i)) p| ≤ v p := by
    grw [Pi.mul_apply, abs_mul, t.weight, one_mul, abs_of_nonneg (le_inf n (t.tube i).1 p)]; exact min_le_left ..
  refine (h.add (slope two_pos (E.tame_gap t · l) fun i p => ?_)).add (slope one_pos t.tame_patch (by simpa using cut t.nonneg))
  grw [gap, Pi.sub_apply, abs_sub, cut (t.trim_nonneg l), Pi.mul_apply, abs_mul, E.abs_le, abs_of_nonneg (t.trim_nonneg l p)]
  linarith [show trim F.z W D l p ≤ D p from min_le_left ..]

set_option maxHeartbeats 400000 in
theorem based (z : ∀ᶠ p in U, 0 < F.z p) (top : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) (mem : x ∈ A.points W) (conv : A.Converges U x) (present : A.Presents x G w)
    (close : A.JetLE x (m + 1) (E.η x - jet w x) ε) {δ} (tail : HasSum (fun i => |π.c (i + N)| * π.r (i + N)) δ)
    (eC : F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2) = C) :
    Based F U (Option.elim · D u) (E.correction l N G + π.upto D N) (E.B * rate F ^ (m + 1) + S + Fintype.card κ * (E.B * (E.B * rate F ^ (m + 1))))
      (δ * (E.R l * C) + ε * (E.R l * C)) := by
  obtain ⟨Λ, norm, prod, eq⟩ := (E.sized l).exists_linear conv mem.1 z m
  rw [eC] at norm
  obtain ⟨β, v, base, sums⟩ := E.base x mem
  choose Q form using fun k => exists_form mem.1 (base k).1
  obtain ⟨Q₀, form₀⟩ := exists_form mem.1 (E.bounded x mem)
  have split {J : Jet n} {Θ v} (c : ℝ) (h : HasForm A x (m + 1) Θ v) (e : J.1 = c • v) :
      Λ (0, J.2) = Λ J - F.cls (F.near F.z U) (X D) * c • F.cls (F.near F.z U) Θ := by
    have flat := prod (f := 1) (h := 1) h (.of_forall fun _ _ _ => rfl)
    rw [one_times, mul_one, ← co_apply, Arch.cls_congr (E.d_eq l ▸ t.trim_eq top) (E.d l).2.one t.tame] at flat
    rw [mul_smul_comm, ← flat, ← Λ.map_smul, ← Λ.map_sub]
    exact congrArg Λ (Prod.ext (sub_eq_zero.2 e).symm (by simp))
  have patch i : ∃ c : ℝ, |c| ≤ 1 ∧ Λ (0, (times x (E.h x i) (E.θ x i)).2) =
      F.co (F.near F.z U) (E.d l * E.f i) * F.cls (F.near F.z U) (π.Θ i) - F.cls (F.near F.z U) (X D) * c • F.cls (F.near F.z U) (π.Θ i) := by
    obtain h | h := E.patch x mem i
    · exact ⟨0, by simp, by rw [h.1, E.co_off (h.2.near conv mem.1), times_zero, zero_mul, zero_smul, mul_zero, sub_zero]; exact Λ.map_zero⟩
    · exact ⟨_, h.2.1, by rw [split ((E.h x i).1 x) h.1 rfl, prod h.1 h.2.2]⟩
  choose c one patch using patch
  have term k : Λ (0, (times x (β k) (v k)).2) = F.cls (F.near F.z U) (X (u k)) * F.cls (F.near F.z U) (Q k) -
      F.cls (F.near F.z U) (X D) * (β k).1 x • F.cls (F.near F.z U) (Q k) := by
    obtain ⟨b, e⟩ := exists_coord mem.1 (β k)
    rw [split ((β k).1 x) (form k) rfl, prod (form k) e, ← co_apply, Arch.cls_congr _ (E.d l * b).2.one (t.base k)]
    filter_upwards [t.trim_eq top, Around.near (A := A) (Q := fun p => u k p = D p * b.1 p)
      ((Eventually.and e (base k).2.2).mono fun y h p a => (h.2 p a).trans (congrArg _ (h.1 p a).symm)) conv mem.1] with p x y
    rw [Subalgebra.coe_mul, ← mul_assoc, E.d_eq, y, ← x, Pi.mul_apply]
  have rest := ((hasSum_nat_add_iff' N).2 (sums _ Λ _ norm)).norm_le_of_bounded (tail.mul_right (E.R l * C)) fun i => by
    rw [Λ.map_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (norm _ _ (E.length x mem _)) (abs_nonneg _)
  have nQ k := (form k).norm_le conv mem.1 z (base k).1
  have smul {c b d : ℝ} {y : F.Local (F.near F.z U)} (h : |c| ≤ b) (k : ‖y‖ ≤ d) : ‖c • y‖ ≤ b * d :=
    (norm_smul ..).trans_le (mul_le_mul h k (norm_nonneg _) ((abs_nonneg _).trans h))
  refine ⟨(Option.elim · (Q₀ + ∑ i ∈ range N, π.c i • c i • π.Θ i - ∑ k, (β k).1 x • Q k) Q), Option.forall.2
    ⟨⟨sub_mem (add_mem form₀.mem (sum_mem fun i _ => F.polys.smul_mem (F.polys.smul_mem (t.bounded i).mem _) _)) (sum_mem fun k _ => F.polys.smul_mem (form k).mem _), ?_⟩,
      fun k => ⟨(form k).mem, (nQ k).trans ?_⟩⟩, ?_⟩
  · simp only [Option.elim, map_sub, map_add, map_sum, map_smul]
    exact norm_sub_le_of_le (norm_add_le_of_le (form₀.norm_le conv mem.1 z (E.bounded x mem))
      ((norm_sum_le_of_le _ fun i _ => smul le_rfl ((smul (one i) ((t.bounded i).cls _)).trans_eq (one_mul _))).trans (sum_le t total)))
      ((norm_sum_le_of_le _ fun k _ => smul (base k).2.1 (nQ k)).trans_eq (by simp))
  · have := E.nonneg; have := rate_pos (F := F)
    have := (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (t.bounded i).nonneg).trans (sum_le t total)
    rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  rw [← norm_neg]
  refine (congrArg _ ?_).trans_le (norm_add_le_of_le rest (norm _ _ close))
  rw [map_sub, E.cls_correction t top, eq present, Fintype.sum_option, Λ.map_sub, Λ.map_sub, split (J := E.η x) 1 form₀ (one_smul ..).symm, one_smul]
  simp only [Option.elim, map_sub, map_add, map_mul, map_sum, map_smul, patch, term, smul_sub, sum_sub_distrib, mul_sub, mul_add, mul_sum, mul_smul_comm]
  abel

end Expansion

variable (F τ W D u π K) in
structure IsCorrection (B ε : ℝ) (l N : ℕ) (ζ : Poly P) : Prop where
  mem : ζ ∈ F.polys
  null : ζ ∈ shallow Y F.z W (2 * l + 4)
  sloped : Sloped F K (W ⊔ 0) (ζ + π.upto D N) B
  deep (U) : IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) → ‖F.cls (F.near F.z U) ζ‖ ≤ ε
  based (U) : IsFinite F τ U → (∀ᶠ p in U, 0 < (((l + 1 : ℝ) • F.z - W) ⊓ W) p) → Based F U (Option.elim · D u) (ζ + π.upto D N) B ε

theorem Based.mono {U ζ a b c d} (h : Based F U u ζ a b) (l : a ≤ c) (k : b ≤ d) : Based F U u ζ c d :=
  h.imp fun _ h => ⟨fun i => ⟨(h.1 i).1, (h.1 i).2.trans l⟩, h.2.trans k⟩

namespace Expansion

theorem exists_correction (E : Expansion A m τ W D u π) (t : Tidy F τ W D u π a) (K) :
    ∃ B ≥ 0, ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ N in atTop, ∃ ζ, IsCorrection F τ W D u π K B ε l N ζ := by
  have p i := mul_nonneg (abs_nonneg (π.c i)) (mul_nonneg (t.pos i).le (t.bounded i).nonneg)
  obtain ⟨S, pS, total⟩ : ∃ S ≥ 0, ∀ N, ∑ i ∈ range N, |π.c i| * (π.r i * a i) ≤ S := ⟨_, tsum_nonneg p, fun N => t.summable.sum_le_tsum _ fun i _ => p i⟩
  have light : Summable fun i => |π.c i| * π.r i := t.summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (t.pos i).le) fun i =>
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (t.pos i).le ((t.one_le i).trans (t.r_le i))) (abs_nonneg _)
  obtain ⟨C, pC, eC⟩ : ∃ C > 0, F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2) = C := ⟨_, by have := rate_pos (F := F); have := F.K_pos; positivity, rfl⟩
  obtain ⟨B, pB, B₁, B₂⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop ((E.B + 1) * rate F ^ (m + 1) + 2 + 2 * S + 1 * S)).and
    (eventually_ge_atTop (E.B * rate F ^ (m + 1) + S + Fintype.card κ * (E.B * (E.B * rate F ^ (m + 1))))))).exists
  refine ⟨B, pB, fun ε₀ p₀ => ?_⟩
  obtain ⟨ε, pε, one, small⟩ : ∃ ε > 0, ε ≤ 1 ∧ (2 * C + S) * ε ≤ ε₀ :=
    ⟨min 1 (ε₀ / (2 * C + S)), by positivity, min_le_left .., (le_div_iff₀' (by positivity)).1 (min_le_right ..)⟩
  filter_upwards [E.norm_gap t pε, E.decays ε pε] with l gap decay
  have pR := (E.sized l).pos
  have twice : (ε / E.R l + ε / E.R l) * (E.R l * C) = 2 * C * ε := by field_simp; ring
  obtain ⟨_, mem, null, sloped, escape, G, w, rfl, present⟩ := E.exists_green t (K := K) l (div_pos pε pR) (div_le_one_of_le₀ (one.trans (E.one_le l)) pR.le)
  filter_upwards [(tendsto_sum_nat_add fun i => |π.c i| * π.r i).eventually_le_const (div_pos pε pR)] with N tail
  rw [add_mul] at small
  refine ⟨E.correction l N G, add_mem mem (sum_mem fun i _ => F.polys.smul_mem (mul_mem (X_mem (E.tame_gap t i l)) (t.bounded i).mem) _),
    add_mem null (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (X_mem_shallow (tame_div (E.tame_gap t i l)) fun p h => by
      simp [Expansion.gap, t.trim_zero h, show 0 ≤ π.e i p from (t.tube i).1 p]))), (E.sloped t (total N) sloped).mono B₁, fun U fin deep => ?_, fun U fin on => ?_⟩
  · rw [correction, map_add, map_sum]
    refine (norm_add_le_of_le ?_ ((norm_sum_le_of_le (n := fun i => |π.c i| * (π.r i * a i) * ε) _ fun i _ => ?_).trans (by grw [← sum_mul, total]))).trans small
    swap
    · rw [map_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (gap U fin deep i) (abs_nonneg _)
    obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) deep
    · rw [escape U ⟨fin.1, esc.2⟩, norm_zero]; positivity
    obtain ⟨Λ, norm, -, eq⟩ := (E.sized l).exists_linear conv mem.1 fin.1 m
    obtain ⟨present, close⟩ := present x (conv.mem_points mem.1 (deep.mono fun _ => pos_of_deep))
    rw [eq present, ← twice, ← eC]
    exact norm _ _ (((decay x mem).sub close).congr (sub_sub_cancel ..).symm le_rfl)
  have top : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p := on.mono fun p q => (sub_pos.1 (lt_min_iff.1 q).1).le
  obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) (Z := W) (on.mono fun p q => (lt_min_iff.1 q).2)
  · refine based_of_norm pB ?_
    rw [E.cls_correction t top, escape U ⟨fin.1, esc.2⟩, sum_eq_zero fun i _ => by rw [E.co_off (E.escape i U fin esc), zero_mul, smul_zero], add_zero, norm_zero]
    exact p₀.le
  exact (E.based t (total N) fin.1 top mem conv (present x mem).1 (present x mem).2 ((summable_nat_add_iff (f := fun i => |π.c i| * π.r i) N).2 light).hasSum eC).mono B₂
    (by grw [tail, ← add_mul, twice, ← small]; exact le_add_of_nonneg_right (by positivity))

end Expansion
end
end FormsAsCovers.Near.Arch
