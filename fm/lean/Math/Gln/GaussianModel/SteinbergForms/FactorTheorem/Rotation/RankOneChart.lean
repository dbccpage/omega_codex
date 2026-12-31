import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.Charts

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts SteinbergForms.Rotation Filter Function
open SteinbergRankThree (AdicField)

noncomputable section
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {z : Hs₂} {g : LeafGroup} {i : Fin 2} {D x : ℝ} {E β : Cell 𝔾} {n n' : ℕ}
  (T : DisjointFramings K (Fin 4))

def chartLabelEnd (A : σ → ((Fin 3 → Hs₂) → Cl) → (Fin 3 → Hs₂) → Cl) : T.label.End := T.label.app fun k => lift front (A k)

def thicknessIdeal (g : LeafGroup) (z : Hs₂) (E β : Cell 𝔾) (i : Fin 2) (x : ℝ) : T.label.Sub :=
  boxes T Fin.castSucc z (fun a => leavesOf g (![E, β, β] a).supp) ![E.peak, β.peak, update β.peak i x]

variable {T} {f : T.label.Fun} {q : σ → (Fin m →₀ ℕ) → (Fin 3 → Hs₂) → Cl}

theorem onFront_mul_eq_comp {A B} (a : IsOper A) (b : IsOper B) : chartLabelEnd T A * chartLabelEnd T B = chartLabelEnd T fun k f => A k (B k f) := by
  rw [chartLabelEnd, chartLabelEnd, chartLabelEnd, ← Jets.app_comp (isOper_lift _ a) (isOper_lift _ b)]; exact congrArg _ (funext₂ fun _ _ => (onFirst_comp ..).symm)

theorem onFront_mix_eq_label_app : chartLabelEnd T (fun k => mix z 2 i (expo D k) (q k)) = T.label.app fun k => mix z 2 i (expo D k) fun e y => q k e fun a => y (front (.inl a)) := by
  simp only [chartLabelEnd, lift_mix, show front (.inl 2) = 2 from rfl]

theorem sub_mem_thicknessIdeal (l : x ≤ D) (k : f ∈ T.label.sections T.cocycle) : f - (slot 2 i).along T.label.toCuts (fun _ => z i) D f ∈ thicknessIdeal T g z E β i x := by
  refine axis_le_boxes (fun _ => measurable_leavesOf ..) 2 i (r := D) (by simpa) ?_
  rw [axis, show (2 : Fin 3).castSucc = 2 from rfl]; exact isAxis_slot.sub_along_mem (Label.mem_sections.1 k).1 D

section
variable (k : Mild (fun i (e : Fin m →₀ ℕ) => e.degree < expo D i) q)
include k

theorem mix_mem {θ u} (a : f ∈ T.label.vanishTo θ u) (b : ∀ z, θ z ≤ 1) (e : ∀ z y, θ ((slot 2 i).set z y) = θ z) :
    chartLabelEnd T (fun k => mix z 2 i (expo D k) (q k)) f ∈ T.label.vanishTo θ u := by
  rw [onFront_mix_eq_label_app]; exact (k.comp (isFn_pi fun a => isFn_apply (front (.inl a)))).app_mem a b e

theorem mix_mem_graph (δ j u f) (a : f ∈ T.label.vanishTo (Edge.dist ⟨.inl 0, 3⟩ δ j) u) :
    chartLabelEnd T (fun k => mix z 2 i (expo D k) (q k)) f ∈ T.label.vanishTo (Edge.dist ⟨.inl 0, 3⟩ δ j) u :=
  mix_mem k a (Edge.dist_le_one _ _ _) (by simp [slot_set, Edge.dist, Edge.base])

theorem mix_mem_thicknessIdeal (h : f ∈ thicknessIdeal T g z E β i D) (x) : chartLabelEnd T (fun k => mix z 2 i (expo D k) (q k)) f ∈ thicknessIdeal T g z E β i x := by
  refine Submodule.mem_comap.1 (SetLike.le_def.1 (boxes_le_comap (isOper_lift front (k.isOper z 2 i)) fun a j f v => ?_) h)
  rw [← chartLabelEnd]
  by_cases e : a = 2 ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    rw [onFront_mix_eq_label_app, (k.comp (isFn_pi fun a => isFn_apply (A := fun _ => Hs₂) (front (.inl a)))).app_eq_zero (by simpa [axis] using v)]; exact zero_mem _
  rw [show ![E.peak, β.peak, update β.peak i x] a j = ![E.peak, β.peak, update β.peak i D] a j by clear v; fin_cases a <;> simp at e <;> simp [*]]
  exact mix_mem k v (fun _ => gap_le_one ..) (by clear v; fin_cases a <;> simp at e <;> simp [slot_set, *])

end

namespace Roomy
variable {Ψ α : Cell 𝔾} (h : Roomy T g z Ψ) {U Z M : K.Sub Unit}

theorem le_rank (top : M ≤ T.source.space) (l : x ≤ D) (ξ : Fin m → Fin n) (ζ : Fin m → Fin n') (stable : ∀ q, Mild (fun i (e : Fin m →₀ ℕ) => e.degree < expo D i) q →
    Almost (secs T M) ((secs T M ⊔ thicknessIdeal T g z E β i D).comap (chartLabelEnd T fun k => mix z 2 i (expo D k) (q k)))) :
    exc M (T.source.sub (thicknessIdeal T g z E β i x)) ≤ exc M (T.source.sub ((thicknessIdeal T g z E β i x).comap (chartLabelEnd T (tilt z i D ξ ζ)))) := by
  have reg (v) := (Reg _).mul_mem (linear_mem z (0 : Fin 3) i ξ) (const_mem (ζ v).1)
  have pos := mild_shear (σ := σ) (c := z) (a := 2) (j := i) (D := D) (u := fun y v => linear z 0 i ξ y * (ζ v).1) reg
  have neg := mild_shear (σ := σ) (c := z) (a := 2) (j := i) (D := D) (u := -fun y v => linear z 0 i ξ y * (ζ v).1) fun v => (Reg _).neg_mem (reg v)
  have e := (onFront_mul_eq_comp (T := T) (isOper_tilt z i D ξ ζ) (neg.isOper z 2 i)).trans (congrArg _ (funext₂ fun k f => shear_neg (by simp [linear, centredCoordinate, slot_set]) _))
  conv_rhs at e => simp only [chartLabelEnd, lift_poly, show front (.inl 2) = 2 from rfl]; rw [← Slot.along]
  refine (excess_le_sum_comap (fun _ : Unit => chartLabelEnd T (tilt z i D ξ ζ)) top top ?_).trans (Fintype.sum_unique _).le
  refine ((Almost.of_le (secs_le_sections T M)).inf (stable _ neg)).trans (.of_le fun f ⟨sec, k⟩ => ?_)
  obtain ⟨a, c, b, d, k⟩ := Submodule.mem_sup.1 k
  have := Submodule.add_mem_sup (Submodule.mem_iSup_of_mem (p := fun _ : Unit => (secs T M).map (chartLabelEnd T (tilt z i D ξ ζ))) () (Submodule.mem_map_of_mem c))
    (Submodule.add_mem _ (x := chartLabelEnd T (tilt z i D ξ ζ) b) (by unfold tilt Rotation.shear; exact mix_mem_thicknessIdeal pos d x) (sub_mem_thicknessIdeal (g := g) (z := z) (E := E) (β := β) (i := i) l sec))
  rwa [← add_assoc, ← map_add, k, ← Module.End.mul_apply, e, add_sub_cancel] at this

include h

theorem deep_le {s t : ℝ} {E' : Cell 𝔾} (off : On (T 0).source.sitesᶜ U) (p : 0 ≤ s) (l : s < t) (le : t ≤ D) (px : 0 < x) (pn : 0 < n) (pn' : 0 < n')
    (big : (m + 1) * D ≤ n * (t - s)) (big' : (m + 1) * D ≤ n' * x) (top : E.peak i ≤ D) (supp : E.supp ⊆ Ψ.supp) (peak : E.peak ≤ Ψ.peak)
    (box : E'.HasBox E (update E.peak i t)) {B} (sub : thicknessIdeal T g z E β i s ≤ B) : ∃ q : (Fin m → Fin n) × (Fin m → Fin n') → _,
      (∀ c, Mild (fun i (e : Fin m →₀ ℕ) => e.degree < expo x i) (q c)) ∧ exc (T.source.space ⊓ U ⊓ (T 0).frame.K (place g z) E') (T.source.sub B) ≤
        ∑ c, exc (T.source.space ⊓ U) (T.source.sub (B.comap (chartLabelEnd T (fun k => mix z 2 i (expo x k) (q c k)) * chartLabelEnd T (tilt z i D c.1 c.2)))) := by
  choose q mq eq using fun ξ : Fin m → Fin n => exists_apply_shear_eq_pow_mul_poly (σ := σ) z (2 : Fin 3) i (linear_mem z 0 i ξ) (by simp [linear, centredCoordinate, slot_set]) px (l.le.trans le) pn' big'
  refine ⟨fun c => q c.1 c.2, fun _ => mq _ _, excess_le_sum_comap _ inf_le_left (inf_le_of_left_le inf_le_left)
    ((h.deep off p l le pn big top supp peak box).trans (.of_le (sup_le (iSup_le fun ξ => ?_) fun f k => ?_)))⟩; swap
  · replace k := only_mem_of_boxes k (fun _ => measurable_leavesOf ..) (measurable_boxes Fin.castSucc fun a => measurable_leavesOf g (![E, β, β] a)) fun p k _ => k 0 trivial
    rw [iSup_const] at k
    exact Submodule.mem_sup_right (sub (Submodule.mem_iSup_of_mem 0 (by simpa only [axis, boxIdeal, Fin.castSucc_zero, Matrix.cons_val_zero] using k)))
  have mult : IsMult fun (k : σ) y => linear z (0 : Fin 4) i ξ y ^ expo s k := (Eventually.exists (linear_mem z 0 i ξ)).choose_spec.isMult_pow (.expo s)
  have ax := (isAxis_slot (c := z) (a := (2 : Fin 4)) (j := i)).isOper (σ := σ) s
  have e : (T.label.mul fun k y => linear z 0 i ξ y ^ expo s k) * (slot 2 i).along T.label.toCuts (fun _ => z i) s =
      ∑ ζ, chartLabelEnd T (fun k => mix z 2 i (expo x k) (q ξ ζ k)) * chartLabelEnd T (tilt z i D ξ ζ) := by
    simp only [onFront_mul_eq_comp ((mq _ _).isOper z 2 i) (isOper_tilt ..)]
    rw [Jets.mul, Slot.along, ← Jets.app_comp mult.isOper ax]; unfold chartLabelEnd
    refine app_eq_sum (mult.isOper.comp ax) (fun ζ => isOper_lift front (((mq ξ ζ).isOper z 2 i).comp (isOper_tilt z i D ξ ζ))) ((eq ξ).mono fun k e f y => ?_)
    obtain ⟨f', y', a, b⟩ := exists_slice (z := z) front f y
    rw [show (0 : Fin 4) = front (.inl 0) from rfl, show (2 : Fin 4) = front (.inl 2) from rfl, ← lift_poly]; simp only [Pi.mul_apply, a, b]; exact (e f' y').symm
  rintro _ ⟨f, k, rfl⟩
  rw [← add_sub_cancel ((slot 2 i).along T.label.toCuts (fun _ => z i) s f) f, map_add, ← Module.End.mul_apply, e, LinearMap.sum_apply]
  exact Submodule.add_mem_sup (sum_mem fun ζ _ => Submodule.mem_iSup_of_mem (ξ, ζ) ⟨f, k, rfl⟩) (sub (mul_mem_boxes mult (sub_mem_thicknessIdeal le_rfl (secs_le_sections T _ k))))

theorem sub_thicknessIdeal {φ : Cell 𝔾} (big : ∀ a, (![E, β, β] a).supp ⊆ Ψ.supp) (supp : φ.supp ⊆ β.supp) (peak : φ.peak ≤ update β.peak i x) :
    T.source.sub (thicknessIdeal T g z E β i x) ≤ (T 0).frame.K (place g z) E ⊔ (T 1).frame.K (place g z) β ⊔ (T 2).frame.K (place g z) φ := by
  have e (F : Fin 4 → Cell 𝔾 → K.Sub Unit) : ⨆ a : Fin 3, F a.castSucc (![E, β, φ] a) ≤ F 0 E ⊔ F 1 β ⊔ F 2 φ :=
    iSup_le fun | 0 => le_sup_of_le_left le_sup_left | 1 => le_sup_of_le_left le_sup_right | 2 => le_sup_right
  exact (h.sub_boxes (ψ := ![E, β, φ]) big fun | 0 => ⟨subset_rfl, le_rfl⟩ | 1 => ⟨subset_rfl, le_rfl⟩ | 2 => ⟨supp, peak⟩).trans (e fun a => (T a).frame.K (place g z))

theorem exists_tilt {s t : ℝ} {τ : Width} {E' φ : Cell 𝔾} (oU : On (T 0).source.sitesᶜ U)
    (oZ : On ((T 0).source.sites ∪ (T 1).source.sites ∪ (T 2).source.sites)ᶜ Z) (lZ : Z ≤ (T 3).source.space) (lα : α ≤ Ψ) (p : 0 < s) (l : s < t) (le : t ≤ τ i)
    (pn : 0 < n) (pn' : 0 < n') (big : (m + 1) * τ i ≤ n * (t - s)) (big' : (m + 1) * τ i ≤ n' * β.peak i)
    (cells : ∀ a, ![E, β, β] a ≠ 0 ∧ (![E, β, β] a).peak ≤ τ ∧ Ψ.HasBox (![E, β, β] a) τ) (box : E'.HasBox E (update E.peak i t)) (supp : φ.supp ⊆ β.supp)
    (peak : φ.peak ≤ update β.peak i s) : ∃ (ξ : Fin m → Fin n) (ζ : Fin m → Fin n'),
      letI M := T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame α
      letI K (a) := (T a).frame.K (place g z)
      exc M (K 0 E ⊔ K 1 β ⊔ K 2 β) + exc (T.source.space ⊓ U ⊓ K 0 E') (M ⊔ (K 0 E ⊔ K 1 β ⊔ K 2 φ)) / (n ^ m * n' ^ m) ≤
        exc (T.source.space ⊓ U ⊔ M) (chartKer (first T front) g z ![E, β, β] (tilt z i (τ i) ξ ζ)) := by
  have pβ : β.peak.Pos := Cell.peak_pos.2 (cells 1).1
  have lβ : β.peak ≤ τ := (cells 1).2.1
  have inside {x} (p : 0 < x) (l : x ≤ τ i) : ∀ a, Ψ.HasBox (![E, β, β] a) (![E.peak, β.peak, update β.peak i x] a)
    | 0, u, k => Cell.mem_of_le ((cells 0).2.2 u k) (Cell.peak_pos.2 (cells 0).1) (cells 0).2.1
    | 1, u, k => Cell.mem_of_le ((cells 1).2.2 u k) pβ lβ
    | 2, u, k => Cell.mem_of_le ((cells 2).2.2 u k) ((forall_update_iff _ fun _ x => 0 < x).2 ⟨p, fun j _ => pβ j⟩) (update_le_iff.2 ⟨l, fun j _ => lβ j⟩)
  have stable {x A} (p : 0 < x) (l) (o : IsOper A) (lin) := h.stable lα oZ lZ o lin (inside p l)
  simp only [← chartLabelEnd.eq_1, ← thicknessIdeal.eq_1] at stable
  have top : T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame α ≤ T.source.space := sup_le inf_le_left inf_le_left
  generalize T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame α = M at stable top
  have small (a) : (![E, β, β] a).supp ⊆ Ψ.supp := fun _ k => Cell.mem_supp ((cells a).2.2 _ k)
  obtain ⟨u, _, k⟩ := Cell.ne_zero.1 (cells 0).1
  obtain ⟨q, mq, sum⟩ := h.deep_le (β := β) oU p.le l le (pβ i) pn pn' big big' ((cells 0).2.1 i) (small 0)
    ((cells 0).2.1.trans (Cell.le_peak ((cells 0).2.2 u (Cell.mem_supp k)))) box (E := E) (le_sup_right (a := secs T M))
  have := Fin.pos_iff_nonempty.1 pn; have := Fin.pos_iff_nonempty.1 pn'
  rw [T.source.sub_sup (secs_le_sections ..), sub_sections_eq top] at sum
  have mean {a : ℝ} {F : (Fin m → Fin n) × (Fin m → Fin n') → ℝ} (l : a ≤ ∑ c, F c) : ∃ c ∈ Finset.univ, a / (n ^ m * n' ^ m) ≤ F c :=
    Finset.exists_le_of_sum_le Finset.univ_nonempty (le_of_eq_of_le (by simp; field) l)
  obtain ⟨c, -, best⟩ := mean ((excess_mono₃ le_rfl (sup_le_sup_left (h.sub_thicknessIdeal small supp peak) M)).trans sum)
  have ker := sub_ker_le (T := T) (u := front) (z := z) (t := fun a => (![E, β, β] a).peak) (fun a => measurable_leavesOf g (![E, β, β] a)) (isOper_tilt z i (τ i) c.1 c.2)
  rw [← chartKer, show (fun a => (![E, β, β] a).peak) = ![E.peak, β.peak, update β.peak i (β.peak i)] by funext a; fin_cases a <;> simp,
    show (fun a => front (.inl a)) = Fin.castSucc from rfl, ← thicknessIdeal, ← chartLabelEnd] at ker
  refine ⟨c.1, c.2, le_trans ?_ (exc_le_of_inf_le₂ (sup_le inf_le_left top) ker)⟩
  rw [exc_sup_left_eq_add₂ _ M]
  refine add_le_add ((excess_mono₃ le_rfl (h.sub_thicknessIdeal (i := i) (x := β.peak i) small subset_rfl (by simp))).trans (le_rank top (lβ i) _ _ fun q k =>
    stable ((pβ i).trans_le (lβ i)) le_rfl (k.isOper z 2 i) (mix_mem_graph k)))
    (best.trans (excess_mono₃ le_rfl (sup_le ((le_sub top).2 ?_) (T.source.sub_mono fun f k => ?_)))); swap
  · rw [Submodule.mem_comap] at k ⊢; rw [Module.End.mul_apply]; exact Submodule.mem_sup_right (mix_mem_thicknessIdeal (mq c) k s)
  have e := onFront_mul_eq_comp (T := T) ((mq c).isOper z 2 i) (isOper_tilt z i (τ i) c.1 c.2)
  rw [e]
  refine stable p (l.le.trans le) (((mq c).isOper z 2 i).comp (isOper_tilt z i (τ i) c.1 c.2)) fun δ j u f k => ?_
  rw [← e, Module.End.mul_apply]; unfold tilt Rotation.shear
  exact mix_mem_graph (mq c) δ j u _ (mix_mem_graph (mild_shear fun v => (Reg _).mul_mem (linear_mem z 0 i c.1) (const_mem (c.2 v).1)) δ j u f k)

end Roomy
end
end SteinbergForms.Lam.Turn
