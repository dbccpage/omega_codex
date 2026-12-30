import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.OperatorLift
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.Defs

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts SteinbergForms.Rotation Filter Topology MeasureTheory Function MulOpposite
open SteinbergRankThree (AdicField Bop)
open scoped Pointwise

noncomputable section
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V V₁ : Type} [Fintype V] [DecidableEq V] [Fintype V₁] {z : Hs₂} {g : LeafGroup}

section
variable {T : DisjointFramings K V} {v : V₁ → V} {Y : V₁ → Set LeafGroup} {t t' : V₁ → Width} {f : T.label.Fun}

theorem measurable_boxes (v : V₁ → V) (y : ∀ a, MeasurableSet (Y a)) : MeasurableSet ((fun (g : V → LeafGroup) a => g (v a)) ⁻¹' .pi .univ Y) :=
  (MeasurableSet.univ_pi y).preimage (by fun_prop)

theorem axis_le_boxes (y : ∀ a, MeasurableSet (Y a)) (a j) {r} (l : t a j ≤ r) : axis T z (v a) j r ≤ boxes T v z Y t := fun _ h =>
  Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem j (only_mem_vanish (measurable_boxes v y) (vanishTo_anti (fun _ => gap_le_one ..) l h)))

theorem cell_dist (a : V) : Edge.dist ⟨.inr (g, z), a⟩ 1 = fun j y => gap (z j) (y a j) := by funext j y; simp [Edge.dist, Edge.base]

theorem cell_le_boxes {ψ : Cell 𝔾} {φ : V₁ → Cell 𝔾} (a) (h : ψ.HasBox (φ a) (t a)) :
    Edge.ker ⟨.inr (g, z), v a⟩ T.label.toCuts (SetLike.coe ψ) ≤ boxes T v z (fun a => leavesOf g (φ a).supp) t := fun _ k =>
  Submodule.mem_iSup_of_mem a (by
    simpa only [cell_dist] using! Edge.mem_ker.1 k 1 (t a) _ (measurable_boxes v fun a => measurable_leavesOf g (φ a)) fun _ x => h _ (x a trivial))

theorem boxes_le_comap {A} (o : IsOper A) (h : ∀ a j, ∀ s ∈ axis T z (v a) j (t a j), T.label.app A s ∈ axis T z (v a) j (t' a j)) :
    boxes T v z Y t ≤ (boxes T v z Y t').comap (T.label.app A) := fun s k => by
  rw [boxes, Submodule.mem_comap, Submodule.mem_comap, only_app _ o]
  exact (iSup₂_le fun a j s k => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem j (h a j s k)) :
    ⨆ (a) (j), axis T z (v a) j (t a j) ≤ (⨆ (a) (j), axis T z (v a) j (t' a j)).comap (T.label.app A)) k

theorem mul_mem_boxes {μ} (o : IsMult μ) (k : f ∈ boxes T v z Y t) : T.label.mul μ f ∈ boxes T v z Y t :=
  boxes_le_comap o.isOper (fun a j _ k => mul_mem_vanish o k (isWeight_of_le_one fun _ y => pow_le_one' (gap_le_one (z j) (y (v a) j)) _)) k

theorem only_mem_of_boxes (k : f ∈ boxes T v z Y t) (y : ∀ a, MeasurableSet (Y a)) {Z} (o : MeasurableSet Z) (l : ∀ p ∈ Z, ∀ a, (p : V → LeafGroup) (v a) ∈ Y a) :
    T.label.only Z f ∈ ⨆ a, T.label.boxIdeal (fun j y => gap (z j) (y (v a) j)) (t a) := by
  replace k := only_mem_iSup (fun _ _ => only_mem_boxIdeal o) _ k
  rwa [only_only o (measurable_boxes _ y), Set.inter_eq_left.2 (by exact fun p k a _ => l p k a)] at k

theorem app_eq_sum {ι : Type} [Fintype ι] {A} {B : ι → σ → ((V → Hs₂) → Cl) → (V → Hs₂) → Cl} (a : IsOper A) (b : ∀ k, IsOper (B k)) (e : ∀ᶠ i in σ.𝒰, ∀ f y, A i f y = ∑ k, B k i f y) :
    T.label.app A = ∑ k, T.label.app (B k) :=
  have e := e.mono fun i e 𝕜 f (_ : IsFn 𝕜 f) => funext fun y => (e f y).trans (Finset.sum_apply y _ (B · i f)).symm
  (Jets.app_congr a (a.congr e) (e.mono fun _ e => e ⊥)).trans (Jets.app_sum fun k _ => b k)

theorem act_mem {θ θ' : Fin 2 → (V → Hs₂) → NNReal} {t} {γ : V → Γ} (b : ∀ j y, θ j y ≤ 1) (e : ∀ j y, θ' j (γ • y) = θ j y) :
    T.label.boxIdeal θ t ≤ (T.label.boxIdeal θ' t).comap (T.label.act T.cocycle γ) := iSup_le fun j _ ⟨_, w, l⟩ =>
  vanishTo_le_boxIdeal _ _ j ⟨_, w.translate T.cocycle γ, Label.le_act l (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (b ..) _))
    fun _ => .of_forall fun i g _ _ y _ => by simp [Cocycle.translate, mul_assoc, ← e]⟩

theorem excess_le_sum_comap {ι : Type} [Fintype ι] {X X'} {B : T.label.Sub} (Φ : ι → T.label.End) (x : X ≤ T.source.space) (x' : X' ≤ T.source.space)
    (h : Almost (secs T X') ((⨆ k, (secs T X).map (Φ k)) ⊔ B)) : exc X' (T.source.sub B) ≤ ∑ k, exc X (T.source.sub (B.comap (Φ k))) := by
  have fin (k) := dim_map_ne_top (dim_map_ne_top (dim_ne_top_of_le T.source.dim_ne_top (secs_le_sections T X)) (Φ k)) B.mkQ
  replace h := (h.map B.mkQ).dim_le
  rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.map_iSup] at h
  rw [← sub_sections_eq x', T.source.excess_sub_eq_realModuleDim, inf_eq_right.2 (secs_le_sections ..)]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => fin k) (h.trans (dim_iSup_le _))).trans_eq
    ((ENNReal.toReal_sum fun k _ => fin k).trans (Finset.sum_congr rfl fun k _ => ?_))
  have := T.source.excess_sub_ker_eq_rdim_map (secs T X) (B.mkQ ∘ₗ Φ k)
  rw [sub_sections_eq x, inf_eq_right.2 (secs_le_sections ..), LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comp] at this
  exact this.symm

end

theorem exists_slice {V₂ : Type} [Fintype V₂] (u : V₁ ⊕ V₂ ≃ V) (f y) : ∃ f' y', (∀ A, lift u A f y = A f' y') ∧
    ∀ a j n (ξ : Fin m → Fin n), linear z (u (.inl a)) j ξ y = linear z a j ξ y' := ⟨_, _, fun _ => rfl, fun _ _ _ _ => rfl⟩

abbrev front : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
abbrev root : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv

def edges (x : LeafGroup × Hs₂) : Option (Fin 3) → Edge (Fin 4)
  | none => ⟨.inl 0, 3⟩
  | some a => ⟨.inr x, a.castSucc⟩

structure Roomy (T : DisjointFramings K (Fin 4)) (g : LeafGroup) (z : Hs₂) (Ψ : Cell 𝔾) : Prop where
  range : Ψ.supp ⊆ Set.range (α := 𝔾) LeafGroup.toTranslationGroup
  window (a) : leavesOf g Ψ.supp ⊆ (T a).label.window
  fills (a) : Fills (T a) z (leavesOf g Ψ.supp) Ψ.peak
  fits : T.Fits (edges (g, z)) fun _ => Ψ

def tilt {n n' : ℕ} (z : Hs₂) (j : Fin 2) (D : ℝ) (ξ : Fin m → Fin n) (ζ : Fin m → Fin n') (i : σ) :=
  shear z (2 : Fin 3) j (expo D i) fun y v => linear z 0 j ξ y * (ζ v).1

theorem isOper_tilt {n n'} (z j D) (ξ : Fin m → Fin n) (ζ : Fin m → Fin n') : IsOper (tilt (σ := σ) z j D ξ ζ) :=
  (mild_shear fun _ => (Reg _).mul_mem (linear_mem z 0 j ξ) (const_mem _)).isOper z 2 j

def chartKer (T : DisjointFramings K (Fin 3)) (g : LeafGroup) (z : Hs₂) (ψ : Fin 3 → Cell 𝔾) (A : σ → ((Fin 3 → Hs₂) → Cl) → (Fin 3 → Hs₂) → Cl) : K.Sub Unit :=
  T.source.sub (LinearMap.ker (jetsAll T z (fun a => leavesOf g (ψ a).supp) (fun a => (ψ a).peak) * T.label.app A))

namespace Roomy
variable {T : DisjointFramings K (Fin 4)} {Ψ α : Cell 𝔾} (h : Roomy T g z Ψ) {U Z : K.Sub Unit}
include h

theorem exists_move {ψ φ : Fin 3 → Cell 𝔾} {r t : Fin 3 → Width} (big : ∀ a, (φ a).supp ⊆ Ψ.supp) (l : ∀ a, (ψ a).supp ⊆ (φ a).supp ∧ (ψ a).peak ≤ r a)
    {δ : Fin 3 → D'ˣ} {Z : Set (Fin 4 → LeafGroup)} (o : MeasurableSet Z) (ne : Z.Nonempty) (mem : ∀ p ∈ Z, ∀ a, (shift g (p a.castSucc) (δ a), t a) ∈ ψ a) :
    ∃ (κ : Fin 4 → Γ) (Y : _), κ 3 = 1 ∧ MeasurableSet Y ∧ (∀ p ∈ Y, κ • p ∈ Z) ∧ ∀ f ∈ T.label.sections T.cocycle,
      T.label.only Z f = T.label.act T.cocycle κ (T.label.only Y f) ∧ ∀ s ∈ boxes T Fin.castSucc z (fun a => leavesOf g (φ a).supp) r,
        T.label.act T.cocycle κ (T.label.only Y s) ∈ ⨆ a, T.label.boxIdeal (Edge.dist ⟨.inr (g, z), a.castSucc⟩ (δ a)) (t a) := by
  obtain ⟨p, k⟩ := ne
  have ex (a : Fin 3) : ∃ γ : Γ, γ.1 = δ a := by
    obtain ⟨x, e⟩ := h.range (big a ((l a).1 (Cell.mem_supp (mem p k a))))
    exact (exists_gamma (g := p a.castSucc * x * g⁻¹) (by simp [e, shift, mul_assoc])).imp fun _ h => h.1
  choose γ e using ex
  let κ : Fin 4 → Γ := Fin.snoc γ 1
  let Y := (κ • ·) ⁻¹' (Z ∩ T.label.window)
  have o' := o.inter T.label.isOpen_window.measurableSet
  have y : MeasurableSet Y := o'.preimage (.of_eval fun a => (measurable_pi_apply (X := fun _ => LeafGroup) a).const_mul (Γ.toGc (κ a)))
  have sub {p} (k : p ∈ Y) (a : Fin 3) : p a.castSucc ∈ leavesOf g (φ a).supp := (l a).1 <| by
    simpa [shift, κ, smul_G, ← e] using Cell.mem_supp (mem _ k.1 a)
  refine ⟨κ, Y, rfl, y, fun _ k => k.1, fun f sec => ⟨?_, fun s b => ?_⟩⟩
  · rw [only_congr o o' (by simp +contextual), show Z ∩ _ = κ • Y from (Set.image_preimage_eq _ (MulAction.surjective κ)).symm,
      Label.act_only_of_mem sec κ y fun p k => Set.mem_univ_pi.2 (Fin.lastCases (by simpa [κ, -Fin.reduceLast] using Set.mem_univ_pi.1 k.2 (.last 3))
        fun a => h.window _ (big a (sub k a)))]
  replace b := only_mem_of_boxes b (fun _ => measurable_leavesOf ..) y fun _ => sub
  rw [← Submodule.mem_comap]
  refine SetLike.le_def.1 (iSup_le fun a s x => ?_) b
  refine Submodule.mem_iSup_of_mem a (act_mem (T := T) (γ := κ) (fun j (y : Fin 4 → Hs₂) => gap_le_one (z j) (y a.castSucc j)) (fun j y => ?_)
    (boxIdeal_anti (fun j (y : Fin 4 → Hs₂) => gap_le_one (z j) (y a.castSucc j)) ((Cell.le_peak (mem p k a)).trans (l a).2) x))
  simp [Edge.dist, Edge.base, κ, smul_eq_unitMat, ← e]

theorem sub_boxes {ψ φ : Fin 3 → Cell 𝔾} {r : Fin 3 → Width} (big : ∀ a, (φ a).supp ⊆ Ψ.supp) (l : ∀ a, (ψ a).supp ⊆ (φ a).supp ∧ (ψ a).peak ≤ r a) :
    T.source.sub (boxes T Fin.castSucc z (fun a => leavesOf g (φ a).supp) r) ≤ ⨆ a, (T a.castSucc).frame.K (place g z) (ψ a) := by
  refine (T.source.sub_sections_inf _).ge.trans ((T.source.sub_mono ?_).trans
    ((T.sub_jointKer_cells (Fin.castSucc_injective 3) (fun _ => (g, z)) ψ).trans_le inf_le_right))
  rintro f ⟨sec, k⟩
  simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap]
  refine fun δ t Z o mem => Z.eq_empty_or_nonempty.elim (by simp +contextual) fun ne => ?_
  obtain ⟨κ, Y, -, -, -, e⟩ := h.exists_move big l o ne mem
  rw [(e f sec).1]; exact (e f sec).2 f k

theorem le_jointKer : T.label.sections T.cocycle ⊓ (Edge.ker ⟨.inl 0, 3⟩ T.label.toCuts (SetLike.coe α) ⊔
    boxes T Fin.castSucc z (fun _ => leavesOf g Ψ.supp) fun _ => Ψ.peak) ≤ jointKer T.label.toCuts (edges (g, z)) fun k => SetLike.coe (k.elim α fun _ => Ψ) := by
  rintro f ⟨sec, k⟩
  obtain ⟨s, a, s', b, rfl⟩ := Submodule.mem_sup.1 k
  simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap]
  refine fun δ t Z o mem => Z.eq_empty_or_nonempty.elim (by simp +contextual) fun ne => ?_
  obtain ⟨κ, Y, one, y, sub, e⟩ := h.exists_move (ψ := fun _ => Ψ) (fun _ => subset_rfl) (fun _ => ⟨subset_rfl, le_rfl⟩) o ne fun p k a => mem p k (some a)
  rw [(e _ sec).1, map_add, map_add, iSup_option]
  refine Submodule.add_mem_sup (act_mem (Edge.dist_le_one _ _) (fun j y => ?_) (Edge.mem_ker.1 a (δ none * κ 0) (t none) Y y fun p k => ?_)) ((e _ sec).2 s' b)
  · simp [edges, Edge.dist, Edge.base, one, smul_eq_unitMat, mul_smul]
  · simpa [edges, Edge.addr, shift, one, smul_G, mul_assoc] using mem _ (sub p k) none

theorem stable (l : α ≤ Ψ) (off : On ((T 0).source.sites ∪ (T 1).source.sites ∪ (T 2).source.sites)ᶜ Z) (le : Z ≤ (T 3).source.space) {A} (o : IsOper A)
    (lin : ∀ δ j t, ∀ s ∈ T.label.vanishTo (Edge.dist ⟨.inl 0, 3⟩ δ j) t, T.label.app (fun i => lift front (A i)) s ∈ T.label.vanishTo (Edge.dist ⟨.inl 0, 3⟩ δ j) t)
    {φ : Fin 3 → Cell 𝔾} {t : Fin 3 → Width} (box : ∀ a, Ψ.HasBox (φ a) (t a)) : letI M := secs T (T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame α)
      Almost M ((M ⊔ boxes T Fin.castSucc z (fun a => leavesOf g (φ a).supp) t).comap (T.label.app fun i => lift front (A i))) := by
  set M := T.source.space ⊓ Z ⊔ T.source.space ⊓ (T 0).frame.D (T 3).frame α
  set B := secs T M ⊔ boxes T Fin.castSucc z (fun a => leavesOf g (φ a).supp) t
  set I := boxes T Fin.castSucc z (fun _ => leavesOf g Ψ.supp) fun _ => Ψ.peak
  have top : M ≤ T.source.space := by simp [M]
  have big : I ≤ B := fun s k => Submodule.mem_sup_right <| by
    have y := measurable_boxes Fin.castSucc fun a => measurable_leavesOf g (φ a)
    obtain e | ⟨p, e⟩ := ((fun (g : Fin 4 → LeafGroup) (a : Fin 3) => g a.castSucc) ⁻¹' .pi .univ fun a => leavesOf g (φ a).supp).eq_empty_or_nonempty
    · simp [boxes, e]
    replace k := only_mem_of_boxes k (fun _ => measurable_leavesOf ..) y fun p k a => Cell.mem_supp (box a _ (k a trivial))
    exact iSup_mono (fun a => boxIdeal_anti (fun _ _ => gap_le_one ..) (Cell.le_peak (box a _ (e a trivial)))) k
  have rel : M ≤ T.source.sub B := (le_sub top).2 (.of_le le_sup_left)
  have main {Z} (off : On ((T 0).source.sites ∪ (T 1).source.sites ∪ (T 2).source.sites)ᶜ Z) (le : Z ≤ (T 3).source.space) :
      Almost (secs T (T.source.space ⊓ Z)) ((secs T (T.source.space ⊓ Z) ⊔ I).comap (T.label.app fun i => lift front (A i))) := by
    rw [show T.source.space ⊓ Z = (first T front).source.space ⊓ Z by
      simp only [DisjointFramings.space_eq]
      exact le_antisymm (inf_le_inf_right _ (le_iInf fun _ => iInf_le ..)) (le_inf (le_iInf (Fin.lastCases (inf_le_of_right_le le)
        fun a => inf_le_of_left_le (iInf_le_of_le a le_rfl))) inf_le_right)]
    exact almost_lift (T := T) (u := front) (fun _ => measurable_leavesOf ..) (fun _ => h.fills _) o (On.mono off (Set.compl_subset_compl.2 (Set.iUnion_subset
      fun | 0, _, k => .inl (.inl k) | 1, _, k => .inl (.inr k) | 2, _, k => .inr k)))
  refine (le_sub top).1 (sup_le ((le_sub inf_le_left).2 ((main off le).trans (.comap (.sup ((le_sub inf_le_left).1 (le_sup_left.trans rel)) (.of_le big)) _))) ?_)
  set D := Edge.ker ⟨.inl 0, 3⟩ T.label.toCuts (SetLike.coe α)
  have forest : Almost (T.label.sections T.cocycle ⊓ (D ⊔ I)) B := T.source.sub_le_sub_iff.1 <| by
    refine ((T.source.sub_sections_inf _).ge.trans (T.source.sub_mono h.le_jointKer)).trans
      ((h.fits.sub_jointKer_of_le (ψ := fun k => k.elim α fun _ => Ψ) (Option.rec l fun _ => le_rfl)).trans (iSup_le (Option.rec ?_ fun a => ?_)))
    exacts [(T.sub_ker_graph (by decide) α).trans_le (le_sup_right.trans rel), T.source.sub_mono (le_sup_of_le_right (cell_le_boxes a (box a)))]
  replace main := (le_sub inf_le_left).2 (main (On.mono (T 3).source.on_space
    (((T.disjoint (by decide)).union_left (T.disjoint (by decide))).union_left (T.disjoint (by decide))).subset_compl_left) le_rfl)
  rw [inf_eq_left.2 (T.space_le 3)] at main
  refine (le_inf (inf_le_of_left_le main) (T.sub_ker_graph (by decide) α).ge).trans ?_
  rw [← T.source.sub_inf, T.source.sub_le_sub_iff]
  refine .trans (.of_le fun s ⟨_, a, b⟩ => ?_) ((forest.sup (.of_le big)).comap _)
  obtain ⟨x, c, y, d, e⟩ := Submodule.mem_sup.1 a
  refine Submodule.mem_sup.2 ⟨x, ⟨secs_le_sections T _ c, eq_sub_of_add_eq e ▸ Submodule.sub_mem_sup (Edge.mem_ker.2 fun δ t Y m k => ?_) d⟩, y, d, e⟩
  rw [only_app _ (isOper_lift _ o)]
  exact (iSup_le (a := (T.label.boxIdeal (Edge.dist ⟨.inl 0, 3⟩ δ) t).comap (T.label.app fun i => lift front (A i)))
    fun j s k => vanishTo_le_boxIdeal _ t j (lin δ j _ s k)) (Edge.mem_ker.1 b δ t Y m k)

theorem deep {i} {s t D : ℝ} {n : ℕ} {E E' : Cell 𝔾} (off : On (T 0).source.sitesᶜ U) (p : 0 ≤ s) (l : s < t) (le : t ≤ D) (pn : 0 < n) (big : (m + 1) * D ≤ n * (t - s))
    (top : E.peak i ≤ D) (supp : E.supp ⊆ Ψ.supp) (peak : E.peak ≤ Ψ.peak) (box : E'.HasBox E (update E.peak i t)) :
    Almost (secs T (T.source.space ⊓ U ⊓ (T 0).frame.K (place g z) E'))
      ((⨆ ξ : Fin m → Fin n, (secs T (T.source.space ⊓ U)).map (T.label.mul fun k y => linear z 0 i ξ y ^ expo s k)) ⊔
        boxes T (fun _ : Fin 1 => 0) z (fun _ => leavesOf g E.supp) fun _ => E.peak) := by
  set I := boxes T (fun _ : Fin 1 => 0) z (fun _ => leavesOf g E.supp) fun _ => E.peak
  obtain ⟨q, mild, eq⟩ := exists_divide (σ := σ) z (0 : Fin 1) i p l le pn big
  have o (ξ) := isOper_lift root ((mild ξ).isOper z 0 i)
  have mult (ξ : Fin m → Fin n) : IsMult fun (k : σ) y => linear z (0 : Fin 4) i ξ y ^ expo s k := (Eventually.exists (linear_mem z 0 i ξ)).choose_spec.isMult_pow (.expo s)
  have ax := isAxis_slot (c := z) (a := (0 : Fin 4)) (j := i)
  replace eq : ∑ ξ, (T.label.mul fun k y => linear z 0 i ξ y ^ expo s k) * T.label.app (fun k => lift root (mix z 0 i (expo D k) (q ξ k))) =
      (slot 0 i).along T.label.toCuts (fun _ => z i) D - (slot 0 i).along T.label.toCuts (fun _ => z i) t := by
    simp only [Jets.mul, ← Jets.app_comp (mult _).isOper (o _)]
    rw [Slot.along, Slot.along, ← Jets.app_sub (ax.isOper D) (ax.isOper t)]
    refine (app_eq_sum ((ax.isOper D).sub (ax.isOper t)) (fun ξ => (mult ξ).isOper.comp (o ξ)) (eq.mono fun k e f y => ?_)).symm
    obtain ⟨f', y', a, b⟩ := exists_slice (z := z) root f y
    rw [show (0 : Fin 4) = root (.inl 0) from rfl, ← lift_poly, ← lift_poly]; simp only [Pi.mul_apply, a, b]; exact (e f' y').symm
  have small : boxes T (fun a => root (.inl a)) z (fun _ => leavesOf g Ψ.supp) (fun _ => Ψ.peak) ≤ I := fun s k => by
    have y := measurable_boxes (fun _ : Fin 1 => (0 : Fin 4)) fun _ => measurable_leavesOf g E
    rw [show (fun a => root (.inl a)) = fun _ => 0 by decide] at k
    replace k := only_mem_of_boxes k (fun _ => measurable_leavesOf ..) y fun p k a => supp (k a trivial)
    exact iSup_mono (fun a => boxIdeal_anti (fun _ _ => gap_le_one ..) peak) k
  have main (ξ) := almost_lift (T := T) (u := root) (X := (second T root).source.space ⊓ U) (fun _ => measurable_leavesOf ..) (fun _ => h.fills _) ((mild ξ).isOper z 0 i)
    (Class.inf _ (On.mono (second T root).source.on_space (Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ =>
      T.disjoint (root.injective.ne Sum.inl_ne_inr)).subset_compl_left) (On.mono off (Set.compl_subset_compl.2 (Set.iUnion_subset (Fin.forall_fin_one.2 subset_rfl)))))
  rw [← inf_assoc, show (first T root).source.space ⊓ (second T root).source.space = T.source.space by
    simp only [DisjointFramings.space_eq]; rw [← root.iInf_comp, iInf_sum]; rfl] at main
  refine (le_sub (inf_le_of_left_le inf_le_left)).1 ((le_inf (inf_le_of_left_le (sub_sections_eq inf_le_left).ge)
    ((inf_le_inf_right _ inf_le_left).trans (T.sub_ker_cell (g, z) 0 E').ge)).trans ?_)
  rw [← T.source.sub_inf, T.source.sub_le_sub_iff, almost_iff_eventually]
  rintro f ⟨sec, a, b⟩
  filter_upwards [eventually_all.2 fun ξ => almost_iff_eventually.1 (main ξ) f a] with e a
  replace b := Submodule.smul_mem _ (op e) (cell_le_boxes (v := fun _ : Fin 1 => 0) (φ := fun _ => E) (t := fun _ => update E.peak i t) 0 box b)
  replace sec : T.label.only .univ (op e • f) = op e • f := (Label.mem_sections.1 (Submodule.smul_mem _ (op e) sec)).1
  generalize op e • f = f at a b sec
  rw [← sub_add_cancel f ((slot 0 i).along T.label.toCuts (fun _ => z i) D f)]
  refine add_mem (Submodule.mem_sup_right (axis_le_boxes (T := T) (z := z) (v := fun _ : Fin 1 => 0) (t := fun _ => E.peak)
    (fun _ => measurable_leavesOf g E) 0 i top (ax.sub_along_mem sec D))) ?_
  rw [← add_eq_of_eq_sub eq, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun ξ _ => ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨x, c, y, d, e⟩ := Submodule.mem_sup.1 (a ξ)
    rw [Module.End.mul_apply, ← e, map_add]
    exact Submodule.add_mem_sup (Submodule.mem_iSup_of_mem ξ ⟨x, c, rfl⟩) (mul_mem_boxes (mult ξ) (small d))
  rw [Slot.along, ← Submodule.mem_comap]
  refine SetLike.le_def.1 (boxes_le_comap (t' := fun _ => E.peak) (ax.isOper t) fun _ j s k => ?_) b
  obtain rfl | n := eq_or_ne j i
  · exact (congrArg (· ∈ _) (ax.along_eq_zero k (by simp))).mpr (zero_mem _)
  · exact ax.along_mem_vanishTo (by simpa [n, axis] using k) (fun _ => gap_le_one ..) (by simp [slot_set, n]) t

end Roomy
end
end SteinbergForms.Lam.Turn
