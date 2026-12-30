import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.Slices

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Cx Filter Topology Finset SteinbergRankThree.Picard.Slices

theorem Tracking.Follows.onStack {K F : Lin} [Tensor K] [Tensor F] {W I κ : Type} [Preorder I] [Fintype I] [Finite κ] {l : Filter W} {t : Tracking K F l}
    {G : Cx F I} {M : W → Like K G} (f : t.Follows M) {Γ : I → K.Sub κ} {Γ' : I → F.Sub κ} (c : G.ι → ∀ j, t.rel (Γ' j) fun _ => Γ j) :
    t.Follows (G := (stack Γ').act G) fun w => letI E := (stack Γ).act (M w).cx; ⟨E.sub, E.mono, E.d_mem, E.bounded⟩ := by
  refine ⟨f.confined.act (stack Γ), fun n j => ?_⟩
  have := t.inf (t.pi fun a => t.pi (c a)) (t.inter fun a : I × κ => t.comap (.pull (·, a)) (f.rel (n - 0) a.1))
  exact this

variable {k K F : Lin} [Tensor k] [Tensor K] [Tensor F] {I J κ : Type} [Preorder I] [Preorder J] [Finite κ] {O : FreeIntComplex} (ω : Oper K O I J) {A E : Cx K I}
  {B X : K.Sub Unit}

omit [Tensor K] in
theorem cx_mk_congr {ι : Type} [Finite ι] {d : Mat ι ι} {s s' : ℤ → J → K.Sub ι} (h : ∀ n j, s n j = s' n j) {a b c e a' b' c' e'} :
    Cx.mk ι d s a b c e = .mk ι d s' a' b' c' e' := by obtain rfl := funext₂ h; rfl

omit [Tensor K] in
theorem apply_cut {ι : Type} [Finite ι] (Y : ℤ → I → K.Sub ι) (j) : ω.apply (fun m S => Y m S ⊓ X.pow ι) j = ω.apply Y j ⊓ X.pow _ := by
  ext; simp only [Lin.Sub.mem_inf, Oper.mem_apply, Lin.Sub.mem_pow, forall_and, Prod.forall, and_assoc]; exact and_congr .rfl (and_congr .rfl forall_comm)

omit [Tensor K] in
theorem act_cut : ω.act (E.cut X) = (ω.act E).cut X := cx_mk_congr fun _ => apply_cut ω _

theorem isExact_face (j : I) : IsExact (Ω := K) fun n _ E _ => E.below n j := fun _ _ _ b _ => exact_cone b rfl j (by simp +contextual)

theorem isExact_act (j : J) : IsExact fun n _ E _ => (ω.act E).below n j := fun _ _ _ b _ =>
  exact_cone (ω.actHom b) (ω.coneIso b).symm.isQuasi.h_eq j fun h _ => by ext; simp [h]

theorem act_mem {P : Class K} {j} (o : E.ι → P (ω.sub j)) (h : ∀ n a, P (E.sub n (ω.corner a j))) (n) : P ((ω.act E).sub n j) :=
  P.inf (P.pi o) (P.inter fun _ => P.comap (h ..))

section
variable [Fintype J] {Γ : J → K.Sub (J × κ)} (s : Supported Γ)

def formulaTestValue (n : ℤ) {A E : Cx K I} (f : A.Hom E) : ℝ := (collect s (ω.actHom f).inr).cone.below n ()

theorem below_collect {Y Y' : Cx K J} (p : Y.Hom Y') (i : Y.In fun j => Apart (Γ j)) (n) :
    (collect s p).cone.below n () = ∑ j, (Nat.card κ * Y'.below n j + rk (Γ j) * Y.below (n + 1) j) - (collect s p).rank n () := by
  rw [Cx.Hom.below_cone, below_eq_sum (h_stack i), below_eq_sum (h_stack fun _ _ => .top_right), sum_add_distrib, rk_top]

theorem formulaTestValue_eq (i : (ω.act E).In fun j => Apart (Γ j)) (b : (ω.act E).In fun _ => Apart B) : formulaTestValue ω s 0 (ofCut E B) =
    ∑ j, (Nat.card κ * (1 - rk B) * (ω.act E).below 0 j + rk (Γ j) * (ω.act E).below 1 j) - rankMod (ω.act E) B Γ := by
  refine (hom_congr (fun f => (collect s f.inr).cone.below 0 ()) (g := ofCut _ B) (act_cut ω) (heq_of_eq (by ext; simp))).trans ?_
  generalize ω.act E = Y at i b
  have e (j) : ((Y.cut B).cycles 0 j).map (ofCut Y B).mat = Y.cycles 0 j ⊓ B.pow _ := by rw [ofCut_mat, Lin.Sub.map_one]; exact inf_right_comm ..
  rw [below_collect s _ i, rank_collect_eq s _ e]; congr 2 with j
  rw [Cx.Hom.below_cone, below_cut (b · j), Cx.Hom.rank, e, excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_eq_right.2 (Y.bounds_le ..), rk_inf_pow (b.cycles 0 j), rk_inf_pow (b.bounds 0 j)]
  have := Y.below_succ 0 j
  rw [h_eq] at this; simp only [zero_add] at this ⊢; rw [this]; ring

theorem formulaTestValue_cut (f : A.Hom E) (a : A.In fun _ => Apart X) (e : E.In fun _ => Apart X) (o : ∀ j, Apart X (ω.sub j)) (g : O.κ → ∀ j, Apart X (Γ j)) (n) :
    formulaTestValue ω s n (f.cut X) = rk X * formulaTestValue ω s n f := by
  have k {E : Cx K I} (e : E.In fun _ => Apart X) : (ω.act E).In fun _ => Apart X := fun n j => act_mem ω (fun _ => o j) (fun _ _ => e ..) n
  rw [formulaTestValue, show (collect s (ω.actHom (f.cut X)).inr).cone = (collect s (ω.actHom f).inr).cone.cut X from
    cx_mk_congr fun _ _ => by simp only [fun Y => funext (apply_cut (X := X) (ι := E.ι) ω Y), apply_cut, prod_inf_pow]]
  exact below_cut fun _ => (Apart X).prod (act_mem (stack Γ) (E := ω.act E) (fun p => (Apart X).pi (g p.2)) (fun _ _ => k e ..) _)
    (act_mem (stack fun _ => ⊤) (fun _ => (Apart X).pi fun _ => Class.top _) (fun _ _ => (k a).cone (k e) (ω.actHom f) ..) _)

end

section
variable {P P₀ : I → Class K} {σ : Angles (QuasiIsoClass P)} {N : ℝ} (le : ∀ j, P₀ j ≤ P j) (pos : 0 ≤ N) (big : ∀ E : Cx K I, E.In P → ∀ S, E.size S ≤ N * σ.mass (cl P E))
include le pos big

theorem isTestValue_below (j : I) : IsTruncatedEulerChar P₀ σ (fun n _ E _ => E.below n j) N := ⟨pos, isExact_face j,
  fun _ _ E _ _ e => by grw [below_le_size, big E (e.mono le)]; gcongr; exact le_add_of_nonneg_left (σ.mass_nonneg _)⟩

variable [DecidableEq I] (avoid : ∀ j S, P S ≤ Apart ((ω.sub j).map (keep (ω.corner · j = S))))
include avoid

omit le in
theorem below_act_le (e : E.In P) (n j) : (ω.act E).below n j ≤ Nat.card O.κ ^ 2 * N * σ.mass (cl P E) :=
  below_le_size.trans ((size_act_le ω j (fun n S => avoid j S (e n S)) (big E e) (mul_nonneg pos (σ.mass_nonneg _))).trans (mul_assoc ..).ge)

theorem exists_isTestValue_act (j : J) : ∃ D, IsTruncatedEulerChar P₀ σ (fun n _ E _ => (ω.act E).below n j) D :=
  ⟨Nat.card O.κ ^ 2 * N, by positivity, isExact_act ω j, fun _ _ E _ _ e => by
    grw [below_act_le ω pos big avoid (e.mono le)]; gcongr; exact le_add_of_nonneg_left (σ.mass_nonneg _)⟩

theorem exists_isTestValue_formula [Fintype J] {Γ : J → K.Sub (J × κ)} (s : Supported Γ) (off : ∀ E : Cx K I, E.In P₀ → (ω.act E).In fun j => Apart (Γ j)) :
    ∃ D, IsTruncatedEulerChar P₀ σ (formulaTestValue ω s) D := by
  refine ⟨∑ j, (Nat.card κ + rk (Γ j)) * (Nat.card O.κ ^ 2 * N), sum_nonneg fun j _ => by have := rk_nonneg (Γ j); positivity, isExact_collect s ω, fun n A E f a e => ?_⟩
  rw [formulaTestValue, below_collect s _ (off E e), sum_mul]
  refine (sub_le_self _ (exc_nonneg ..)).trans (sum_le_sum fun j _ => ?_)
  have := rk_nonneg (Γ j); have k := below_act_le ω pos big avoid (e.mono le)
  rw [Cx.Hom.below_cone]
  linear_combination (Nat.card κ : ℝ) * (k n j + below_act_le ω pos big avoid a (n + 1) j + (ω.actHom f).rank_nonneg n j) +
    rk (Γ j) * (k (n + 1) j + (Nat.card O.κ : ℝ) ^ 2 * N * σ.mass_nonneg (cl P A))

end

omit [Tensor K] [Tensor F] in
theorem supported_iff [Fintype J] {Γ : J → K.Sub (J × κ)} : Supported Γ ↔ ∀ j p, ¬j ≤ p.1 → Γ j ≤ .ker (.pull fun _ : Unit => p) :=
  ⟨fun s j p n x h => by simpa [funext_iff] using s p h n, fun s p j x h n => by simpa [funext_iff] using s j p n h⟩

theorem Supported.map [Fintype J] {Γ : J → K.Sub (J × κ)} (s : Supported Γ) (e : SitedFieldEmbedding K F) : Supported fun j => e (Γ j) :=
  supported_iff.2 fun j p n => by simpa using e.mono (supported_iff.1 s j p n)

namespace Tracking.Follows
variable {W : Type} {l : Filter W} {t : Tracking K F l} {G G' : Cx F I} {M : W → Like K G} {N : W → Like K G'} (f : t.Follows M)
include f

theorem eventually_below (j) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ w in l, ∀ n, G.below n j ≤ (M w).cx.below n j + ε := f.confined.eventually_below (t.h (f.rel · j)) pos

theorem act (e : SitedFieldEmbedding K F) (c : ∀ j, t.rel (e (ω.sub j)) fun _ => ω.sub j) : t.Follows (G := (ω.map e.toHom).act G) fun w =>
    ⟨(ω.act (M w).cx).sub, (ω.act (M w).cx).mono, (ω.act (M w).cx).d_mem, (ω.act (M w).cx).bounded⟩ := ⟨f.confined.act ω, t.act f.rel ω e.toHom c⟩

theorem cone (f' : t.Follows N) (g : G.Hom G') (h : ∀ w {n j x}, x ∈ (M w).sub n j → g.mat.app x ∈ (N w).sub n j) : t.Follows (G := g.cone) fun w =>
    letI c := (⟨g.mat, g.comm, h w⟩ : (M w).cx.Hom (N w).cx).cone; ⟨c.sub, c.mono, c.d_mem, c.bounded⟩ :=
  ⟨f.confined.cone f'.confined fun w => ⟨g.mat, g.comm, h w⟩, fun _ _ => t.prod (f.rel ..) (f'.rel ..)⟩

end Tracking.Follows

namespace Mixing
variable {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K F} {S R : Set Site} (m : Mixing i e B S R)

theorem sees_face (j : I) : m.Sees (fun n _ E _ => E.below n j) fun n _ E _ => E.below n j :=
  ⟨isExact_face j, .of_forall fun _ _ _ _ _ _ _ e _ => below_cut (e · j), fun f _ => f.confined.eventually_below (m.track.h (f.rel · j))⟩

variable (ω : Oper k O I J) (o : ∀ j, On Rᶜ (ω.sub j))
include o

theorem sees_act (j : J) : m.Sees (fun n _ E _ => ((ω.map i.toHom).act E).below n j) fun n _ E _ => (((ω.map i.toHom).map e.toHom).act E).below n j :=
  ⟨isExact_act _ j, (shared_on (o j)).mono fun _ z X _ E _ x _ e _ => by
    rw [act_cut]; exact below_cut (act_mem (P := Apart X) _ (fun _ => On.indep_compl (i.on z) x) fun _ _ => e ..),
    fun f _ => (f.act (ω.map i.toHom) e fun j => m.const (o j)).eventually_below j⟩

theorem sees_formula [Fintype J] {Γ : J → k.Sub (J × κ)} (s : Supported Γ) (g : O.κ → ∀ j, On Rᶜ (Γ j)) :
    m.Sees (formulaTestValue (ω.map i.toHom) (s.map i)) (formulaTestValue ((ω.map i.toHom).map e.toHom) ((s.map i).map e)) := by
  refine ⟨isExact_collect _ _, (eventually_all.2 fun j => (shared_on (o j)).and (eventually_all.2 fun a => shared_on (g a j))).mono fun _ z _ _ _ f x a e =>
    formulaTestValue_cut _ _ f a e (fun j => On.indep_compl (i.on (z j).1) x) fun a j => On.indep_compl (i.on ((z j).2 a)) x, fun {G M} f ε => ?_⟩
  have r := f.act (ω.map i.toHom) e fun j => m.const (o j)
  have r' := (f.cut m.value).act (ω.map i.toHom) e fun j => m.const (o j)
  have c := r'.cone r (((ω.map i.toHom).map e.toHom).actHom (ofCut G (e B))) fun w => ((ω.map i.toHom).actHom (ofCut (M w).cx (m.stage w).value)).mem
  exact ((r.onStack (Γ := fun j => i (Γ j)) fun p j => m.const (g p.2 j)).cone (c.onStack (Γ := fun _ => ⊤) fun _ _ => m.track.top) (collect ((s.map i).map e) (Cx.Hom.inr _))
    fun w => (collect (s.map i) ((ω.map i.toHom).actHom (ofCut (M w).cx (m.stage w).value)).inr).mem).eventually_below ()

end Mixing
end SteinbergForms.Descent.Transport
