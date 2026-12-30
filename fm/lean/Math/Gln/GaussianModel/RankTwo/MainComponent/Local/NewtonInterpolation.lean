import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Local.MeanLengthBounds
import Gln.GaussianModel.RankTwo.MainComponent.Local.Operators
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
open GaussianFoundations.Laurent (Op)

namespace Axis
variable {a : Axis} {s t : Finset a} {d u : ℝ}

theorem mass_nonneg (a : Axis) (s) : 0 ≤ a.mass s := mul_nonneg (Nat.cast_nonneg _) a.pos.le
@[gcongr] theorem mass_mono (h : s ⊆ t) : a.mass s ≤ a.mass t := by have := a.pos; unfold mass; gcongr
@[simp] theorem mass_empty : a.mass ∅ = 0 := by simp [mass]
@[simp] theorem mass_singleton (r) : a.mass {r} = a.ε := by simp [mass]
theorem mass_union (h : Disjoint s t) : a.mass (s ∪ t) = a.mass s + a.mass t := by simp [mass, card_union_of_disjoint h, add_mul]

theorem mass_union_le (s t : Finset a) : a.mass (s ∪ t) ≤ a.mass s + a.mass t := by
  rw [← union_sdiff_self_eq_union, mass_union disjoint_sdiff]; gcongr; exact sdiff_subset

theorem exists_subset (t : Finset a) (p : 0 ≤ d) : ∃ s ⊆ t, a.mass s ≤ d ∧ (s = t ∨ d - a.ε ≤ a.mass s) := by
  induction t using Finset.induction with
  | empty => exact ⟨∅, by simpa⟩
  | insert r t _ ih =>
    by_cases k : a.mass (insert r t) ≤ d
    · exact ⟨_, subset_rfl, k, .inl rfl⟩
    obtain ⟨s, i, l, h⟩ := ih
    have := mass_union_le {r} t
    rw [← insert_eq, mass_singleton] at this
    exact ⟨s, i.trans (subset_insert ..), l, .inr (h.elim (by rintro rfl; linarith) id)⟩

def Fits (a : Axis) (s : Finset a) (u d : ℝ) : Prop := ∃ s₀ s₁, Disjoint s₀ s₁ ∧ s₀ ∪ s₁ = s ∧ a.mass s₀ ≤ u ∧ (a.mass s₁ ≤ d ∨ #s₁ ≤ 1)

theorem fits_singleton (r) (p : 0 ≤ u) : a.Fits {r} u d := ⟨∅, {r}, by simpa⟩

theorem fits_of_le (p : 0 ≤ u) (h : a.mass s ≤ u + d - a.ε) : a.Fits s u d := by
  obtain ⟨t, i, l, k⟩ := exists_subset s p
  have := mass_union (disjoint_sdiff (s := t) (t := s))
  rw [union_sdiff_of_subset i] at this
  exact ⟨t, _, disjoint_sdiff, union_sdiff_of_subset i, l, k.symm.imp (fun _ => by linarith) (by rintro rfl; simp)⟩

end Axis

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω : Type} {U Y Z : K.Mod Unit} {f e : Op K} {σ τ Θ u : ℝ}

theorem opImage_le_iff_le : opImage f Y ≤ Z ↔ Y ≤ (sub f.graph).relPreimage Z := by
  simp [opImage_le_iff, rel_sub_graph, SetLike.le_def (S := Y)]

theorem opImage_sup : opImage f (Y ⊔ Z) = opImage f Y ⊔ opImage f Z := GaloisConnection.l_sup fun _ _ => opImage_le_iff_le
theorem opImage_twist : opImage f (twist u Y) = twist u (opImage f Y) := by rw [opImage, opImage, Hom.map_relImage, twist_sub]
theorem opImage_ball (u) : opImage f (ball u) = twist u (opImage f (ball 0)) := by simp [← opImage_twist]
theorem opImage_sub (J : K.Sub Unit) : opImage f (sub J) = sub (f.graph.relImage J) := (Hom.map_relImage ..).symm

theorem opImage_le_sup_sub (f e : Op K) : opImage f Y ≤ opImage e Y ⊔ opImage (f - e) Y := opImage_le_iff.2 fun x m =>
  Lin.Sub.mem_sup.2 ⟨_, mem_opImage.2 ⟨x, m, rfl⟩, _, mem_opImage.2 ⟨x, m, rfl⟩, by simp⟩

theorem opImage_le_sup_sub' (f e : Op K) : opImage e Y ≤ opImage f Y ⊔ opImage (f - e) Y := opImage_le_iff.2 fun x m =>
  Lin.Sub.mem_sup.2 ⟨_, mem_opImage.2 ⟨x, m, rfl⟩, _, mem_opImage.2 ⟨-x, neg_mem m, rfl⟩, by simp⟩

section
variable {ρ γ : Axis} {S : Set Site} {ker : ρ → γ → K.Sub Unit} {J : K.Sub Unit}

theorem on_graph_sub (h : On S f.graph) (k : On S e.graph) : On S (f - e).graph := by
  have : (-1 : Op K).graph = relOfMat (-1) := by
    ext x; rw [← Sum.elim_comp_inl_inr x]; change Lin.Sub.Rel _ _ _ ↔ Lin.Sub.Rel _ _ _; simp [GaussianFoundations.Laurent.unit_fun_eq]
  rw [sub_eq_add_neg, ← neg_one_mul, Op.graph_add, Op.graph_mul, this]
  exact Class.relComp _ (Class.relOfMat ..) (Class.relComp _ (Class.relProd _ h (Class.relComp _ (Class.relOfMat ..) k)) (Class.relOfMat ..))

theorem opImage_le_twist_sup (o : On S f.graph) (j : On S J) (y : Lies Sᶜ Y) (h : opImage f (ball 0) ≤ ball u ⊔ sub J) : opImage f Y ≤ twist u Y ⊔ sub J := by
  rw [opImage_eq_mul (by sites)]; simpa using mul_le_sup h y (lies_opImage o)

theorem IsFunction.image_le (h : IsFunction S ker f) (y : Lies Sᶜ Y) : opImage f Y ≤ Y := by
  simpa [twist_zero] using opImage_le_twist_sup h.on (Class.bot _) y (le_sup_of_le_left h.integral)

end

theorem newton_aux {α} [DecidableEq α] {V : α → K.Mod Unit} {s t : Finset α} (g : Finset α → ℝ) (v : ∀ a, U ≲ V a) (d : Disjoint s t)
    (h : ∀ s' ⊆ s, ∀ t, Disjoint s' t → g t ≤ len (U ⊓ s'.inf V) (t.inf V)) : ∑ a ∈ s, g {a} + g t ≤ len U ((s ∪ t).inf V) := by
  induction s using Finset.induction generalizing t with
  | empty => simpa using h ∅ subset_rfl t d
  | insert a s n ih =>
    rw [inf_union, len_inf_eq _ _ _ (by simp [v]), sum_insert n, add_comm (g _)]
    refine add_le_add ?_ (h _ subset_rfl t d)
    simpa only [union_singleton] using ih (disjoint_singleton_right.2 n) fun s' i => h s' (i.trans (subset_insert ..))

namespace Grid
variable (C : Grid K P Ω) {A : P → K.Sub Unit} {ω : Ω} {s s' s₀ s₁ : Finset C.ρ} {t t' t₀ t₁ : Finset C.γ}

theorem van_point (r c) : C.van A ω {r} {c} Θ = ball Θ ⊔ sub ((C.cone ω).ker r c ⊔ A (C.pt ω r c)) := by simp [van, Cone.van]

theorem le_van_iff : Y ≤ C.van A ω s t Θ ↔ ∀ r ∈ s, ∀ c ∈ t, Y ≤ ball Θ ⊔ sub ((C.cone ω).ker r c ⊔ A (C.pt ω r c)) := by simp [van, Cone.van]

theorem van_le {r c} (h : r ∈ s) (k : c ∈ t) : C.van A ω s t Θ ≤ ball Θ ⊔ sub ((C.cone ω).ker r c ⊔ A (C.pt ω r c)) := C.le_van_iff.1 le_rfl r h c k

@[gcongr] theorem van_mono (i : s' ⊆ s) (j : t' ⊆ t) (l : σ ≤ τ) : C.van A ω s t τ ≤ C.van A ω s' t' σ :=
  C.le_van_iff.2 fun _ h _ k => (C.van_le (i h) (j k)).trans (by gcongr)

theorem ball_le_van : ball Θ ≤ C.van A ω s t Θ := C.le_van_iff.2 fun _ _ _ _ => le_sup_left
theorem within_van (h : Y ≲ ball 0 := by within) : Y ≲ C.van A ω s t Θ := h.trans (ball_within C.ball_le_van 0)

theorem ker_le_van (r) : sub (univ.inf ((C.cone ω).ker r)) ≤ C.van A ω {r} t Θ := C.le_van_iff.2 fun _ h c _ =>
  le_sup_of_le_right (sub.mono (le_sup_of_le_left (mem_singleton.1 h ▸ inf_le (mem_univ c))))

@[simp] theorem twist_van : twist u (C.van A ω s t Θ) = C.van A ω s t (u + Θ) := eq_of_forall_le_iff fun Y => by
  rw [le_twist_iff, le_van_iff, le_van_iff]; simp only [← le_twist_iff]; simp

theorem van_swap : C.swap.van A ω t s Θ = C.van A ω s t Θ := Cone.van_swap ..
theorem van_eq_inf : C.van A ω s t Θ = s.inf fun r => C.van A ω {r} t Θ := by simp [van, Cone.van]
theorem van_eq_inf' : C.van A ω s t Θ = t.inf fun c => C.van A ω s {c} Θ := by simp only [← C.van_swap]; exact C.swap.van_eq_inf
theorem van_union : C.van A ω (s ∪ s') t Θ = C.van A ω s t Θ ⊓ C.van A ω s' t Θ := inf_union
theorem van_union' : C.van A ω s (t ∪ t') Θ = C.van A ω s t Θ ⊓ C.van A ω s t' Θ := by simp only [← C.van_swap]; exact C.swap.van_union
@[simp] theorem van_empty : C.van A ω ∅ t Θ = ⊤ := rfl
@[simp] theorem van_empty' : C.van A ω s ∅ Θ = ⊤ := C.van_swap.symm

theorem len_slice_le {N : K.Sub Unit} (a : ∀ z, On C.sitesᶜ (A z)) (n : On C.sitesᶜ N) (l : Y ≤ lat N) (h : σ ≤ τ) :
    ValuedField.len (Y ⊓ C.van A ω s t σ) (C.van A ω s t τ) ≤ ∑ r ∈ s, ∑ c ∈ t, (τ - σ) * (C.μ * exc N (A (C.pt ω r c))) := by
  have b : Y ⊓ C.van A ω s t σ ≲ ball 0 := by within
  rw [C.van_eq_inf (Θ := τ)]
  refine (len_finsetInf_le _ _ _ fun _ _ => C.within_van).trans (sum_le_sum fun r m => ?_)
  rw [C.van_eq_inf' (s := {r})]
  refine (len_finsetInf_le _ _ _ fun _ _ => C.within_van).trans (sum_le_sum fun c m' => ?_)
  rw [van_point]
  refine (len_le_of_sub_le (sub_nonneg.2 h) (((twist _).mono inf_le_right).trans ?_) le_sup_right).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h))
  · rw [twist_van, sub_add_cancel]; exact C.van_le m m'
  · refine (excess_mono₃ (le_lat_iff.1 (inf_le_of_left_le l)).1 le_rfl).trans_eq ?_
    simpa only [top_inf_eq, Cone.exc_ker] using excess_inf_sup_of_on_compl₂ (Class.top _) ((C.cone ω).on_ker r c) n (a (C.pt ω r c))

theorem image_van_le (a : ∀ z, On C.sitesᶜ (A z)) (h : IsFunction C.sites (C.cone ω).ker f)
    (k : ∀ r ∈ s, ∀ c ∈ t, opImage f (ball 0) ≤ ball u ⊔ sub ((C.cone ω).ker r c)) : opImage f (C.van A ω s t Θ) ≤ C.van A ω s t (u + Θ) :=
  C.le_van_iff.2 fun r m c m' => by
    grw [C.van_le m m', Hom.map_sup, opImage_sup, opImage_sup, h.image_le (lies_sub.2 (a _)), opImage_sub, h.keeps, opImage_ball, k r m c m']
    simp [add_comm u, sup_assoc]

theorem image_van (a : ∀ z, On C.sitesᶜ (A z)) (h : IsFunction C.sites (C.cone ω).ker f) : opImage f (C.van A ω s t Θ) ≤ C.van A ω s t Θ := by
  simpa using C.image_van_le (s := s) (t := t) (Θ := Θ) a h fun _ _ _ _ => le_sup_of_le_left h.integral

section
variable (m : C.ρ.mass s₀ ≤ u) (m' : C.γ.mass t₀ ≤ u)
include m m'

theorem eqn_le (y : Lies C.sitesᶜ Y) : opImage ((C.cone ω).eqn s₀ t₀ u) Y ≤ Y := ((C.cone ω).isFunction m m').image_le y

theorem eqn_level (r c) : opImage ((C.cone ω).eqn s₀ t₀ u) (ball 0) ≤ ball u ⊔ sub ((C.cone ω).ker r c) :=
  (le_sup_left.trans ((C.cone ω).value m m' r c).le).trans (by split_ifs <;> simp)

theorem eqn_le_van (l : Y ≤ ball 0) : opImage ((C.cone ω).eqn s₀ t₀ u) Y ≤ C.van A ω s t u :=
  C.le_van_iff.2 fun r _ c _ => by grw [l, C.eqn_level m m' r c]; gcongr; exact le_sup_left

theorem eqn_van (a : ∀ z, On C.sitesᶜ (A z)) : opImage ((C.cone ω).eqn s₀ t₀ u) (C.van A ω s t Θ) ≤ C.van A ω s t (u + Θ) :=
  C.image_van_le a ((C.cone ω).isFunction m m') fun r _ c _ => C.eqn_level m m' r c

theorem eqn_vanishes (l : Y ≤ ball 0) (h : s ⊆ s₀ ∨ t ⊆ t₀) : opImage ((C.cone ω).eqn s₀ t₀ u) Y ≤ C.van A ω s t Θ :=
  C.le_van_iff.2 fun r i c j => (opImage_mono l).trans <| (le_sup_left.trans ((C.cone ω).value m m' r c).le).trans <| by
    rw [ite_eq_left (h.imp (· i) (· j))]; gcongr <;> simp

theorem eqn_preimage (a : ∀ z, On C.sitesᶜ (A z)) (d : Disjoint s₀ s) (d' : Disjoint t₀ t) :
    (sub ((C.cone ω).eqn s₀ t₀ u).graph).relPreimage (C.van A ω s t (u + Θ)) = C.van A ω s t Θ := by
  refine le_antisymm (C.le_van_iff.2 fun r i c j => ?_) (opImage_le_iff_le.1 (C.eqn_van m m' a))
  have v := (C.cone ω).value m m' r c
  have f := (C.cone ω).isFunction m m'
  have keeps := f.keeps r c; have o := f.on; have := lies_opImage o; have oJ := (C.cone ω).on_ker r c; have oA := a (C.pt ω r c)
  rw [ite_eq_right (not_or.2 ⟨disjoint_right.1 d i, disjoint_right.1 d' j⟩)] at v
  grw [C.van_le i j]; clear f
  generalize (C.cone ω).eqn s₀ t₀ u = e, (C.cone ω).ker r c = J, A (C.pt ω r c) = B at *
  have inj : e.graph.relPreimage J = J := by
    have l : J ≤ e.graph.relPreimage J := by rw [← sub_le_sub_iff_le, Hom.map_relPreimage, ← opImage_le_iff_le, opImage_sub]; gcongr
    have v' := congrArg (fun Y : K.Mod Unit => span Y) v
    simp only [opImage, Hom.map_sup, Hom.map_relImage, span_sub, span_ball, top_sup_eq] at v'
    obtain ⟨Φ, q⟩ : ∃ Φ : K.Map Unit Unit, Φ.graph = e.graph := ⟨_, Lin.Map.graph_ofGraph _ Op.graph_fst Op.graph_inr⟩
    rw [← q] at l v' ⊢
    have a := Φ.rk_exact (⊤ ⊓ Φ.preimage J)
    rw [inf_assoc, ← Φ.preimage_inf, inf_bot_eq, Φ.image_inf_preimage, top_inf_eq (Φ.preimage J)] at a
    have := rk_sup_add_inf (Φ.image ⊤) J
    rw [show Φ.image ⊤ ⊔ J = ⊤ from v'] at this
    exact (eq_of_le_of_rk_le (b := Φ.preimage J) l (by linarith [Φ.rk_exact ⊤])).symm
  have l : ball (u + Θ) ⊔ sub (J ⊔ B) ≤ opImage e (ball Θ ⊔ sub B) ⊔ sub J := by
    rw [opImage_eq_mul (by sites)]
    simpa using mul_le_sup (S := C.sites) (Y := ball Θ ⊔ sub B) (le_sup_left.trans v.ge) (by sites)
  intro x h
  obtain ⟨_, h, e'⟩ := mem_relPreimage.1 h
  obtain ⟨_, i, j, hj, s⟩ := Lin.Sub.mem_sup.1 (l h)
  obtain ⟨b, hb, rfl⟩ := mem_opImage.1 i
  rw [Hom.map_sup, sup_comm (sub J), ← sup_assoc]
  refine Lin.Sub.mem_sup.2 ⟨b, hb, x - b, ?_, by simp⟩
  rw [← inj, Hom.map_relPreimage]
  exact mem_relPreimage.2 ⟨j, hj, rel_sub_graph.2 (by simp [rel_sub_graph.1 e', ← s])⟩

theorem eqn_shorter (a : ∀ z, On C.sitesᶜ (A z)) (d : Disjoint s₀ s) (d' : Disjoint t₀ t) :
    Shorter Y (C.van A ω s t Θ) (opImage ((C.cone ω).eqn s₀ t₀ u) Y) (C.van A ω s t (u + Θ)) := fun x h => by
  rw [len_opImage ⟨x, h⟩]; rw [← opImage_twist, opImage_le_iff_le] at h
  rw [C.eqn_preimage m m' a d d'] at h ⊢; exact ⟨h, le_rfl⟩

theorem newton (a : ∀ z, On C.sitesᶜ (A z)) (y : Lies C.sitesᶜ Y) (l : Y ≤ ball 0) (d : Disjoint s₀ s₁) (d' : Disjoint t₀ t₁) (ω Θ) :
    letI g := fun s => ∑ c ∈ t₀, ValuedField.len Y (C.van A ω s {c} Θ) + ValuedField.len Y (C.van A ω s t₁ Θ)
    ∑ r ∈ s₀, g {r} + g s₁ ≤ ValuedField.len (Y ⊓ C.van A ω univ univ u) (C.van A ω (s₀ ∪ s₁) (t₀ ∪ t₁) (u + Θ)) := by
  rw [C.van_eq_inf (s := s₀ ∪ s₁)]
  refine newton_aux (fun s => ∑ c ∈ t₀, ValuedField.len Y (C.van A ω s {c} Θ) + ValuedField.len Y (C.van A ω s t₁ Θ)) (fun _ => C.within_van) d fun s' i s d => ?_
  rw [← van_eq_inf, ← van_eq_inf, C.van_eq_inf' (s := s) (Θ := u + Θ)]
  refine newton_aux (fun t => ValuedField.len Y (C.van A ω s t Θ)) (fun _ => C.within_van) d' fun t' j t d' => ?_
  have m := (Axis.mass_mono i).trans m; have m' := (Axis.mass_mono j).trans m'
  rw [← van_eq_inf', ← van_eq_inf']
  refine ((C.eqn_shorter m m' a d d').trans (.of_le (le_inf (le_inf (le_inf (C.eqn_le m m' y) (C.eqn_le_van m m' l)) (C.eqn_vanishes m m' l (.inl subset_rfl)))
    (C.eqn_vanishes m m' l (.inr subset_rfl))) le_rfl) (u + Θ) ?_).2
  grw [inf_le_left, inf_le_left, inf_le_left, l, twist_ball, add_zero]; exact C.ball_le_van

end

theorem isolates {θ} (y : Lies C.sitesᶜ Y) (m : C.γ.mass t₀ ≤ u) (p : C.ρ.ε ≤ θ ∧ C.γ.ε ≤ θ) (h : C.ρ.mass s ≤ 2 * u - 20 * θ) {r} (i : r ∈ s) (ω) :
    ∃ X ≤ Y, opImage ((C.cone ω).eqn ∅ t₀ u) Y ≤ X ⊔ (twist θ Y ⊔ sub (univ.inf ((C.cone ω).ker r))) ∧
      X ≤ opImage ((C.cone ω).eqn ∅ t₀ u) Y ⊔ (twist θ Y ⊔ sub (univ.inf ((C.cone ω).ker r))) ∧
        ∀ r' ∈ s, r' ≠ r → X ≤ twist θ Y ⊔ sub (univ.inf ((C.cone ω).ker r')) := by
  obtain ⟨f, F, k⟩ := (C.cone ω).rows m θ p.1 p.2 s h r i
  have o (r) : On C.sites (univ.inf ((C.cone ω).ker r)) := by have := (C.cone ω).on_ker r; sites
  have e := opImage_le_twist_sup (on_graph_sub F.on ((C.cone ω).isFunction (s := ∅) (by simpa using (Axis.mass_nonneg ..).trans m) m).on) (o r) y
    (u := θ) (by simpa using k r i)
  exact ⟨_, F.image_le y, (opImage_le_sup_sub' ..).trans (sup_le_sup_left e _), (opImage_le_sup_sub ..).trans (sup_le_sup_left e _),
    fun r' i n => opImage_le_twist_sup F.on (o r') y (by simpa [n] using k r' i)⟩

end Grid
end RankTwoForms.Component
