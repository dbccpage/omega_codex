import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Packing
import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations Maass IntegralOperators Filter Topology
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {n W : ℕ} [NeZero n] {ι κ I : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {S : ι → A.Parts} {ν : Nets.Sides ι κ}
  {Φ : Nets.Functional S ν W} {l : Filter I} {x : ℝ} {U V : Set Site}

theorem blockMap_integral {α β : Type} [Fintype α] [Fintype β] {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ i, Finite (τ i)] {f : ∀ i j, K.Map (σ i) (τ j)}
    (h : ∀ i j, (f i j).act (ball 0) ≤ ball 0) : (blockMap f).act (ball 0) ≤ ball 0 := by
  iterate 2 refine sum_induction _ (Lin.Map.act · (ball 0) ≤ ball 0) (fun _ _ a b => (act_add_le _ _ _).trans (sup_le a b)) (by simp) fun _ _ => ?_
  grw [act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, h, map_ball_le]

theorem exists_blocks {α : Type} [Fintype α] {σ τ : α → Type} [∀ i, Finite (σ i)] [∀ i, Finite (τ i)] (f : ∀ i, K.Map (σ i) (τ i)) (h : ∀ i, (f i).act (ball 0) ≤ ball 0) :
    ∃ F : K.Map (Σ i, σ i) (Σ i, τ i), F.act (ball 0) ≤ ball 0 ∧ ∀ x i k, F x ⟨i, k⟩ = f i (x ⟨i, ·⟩) k := by
  classical
  refine ⟨∑ i, ((Lin.Map.ofMat (.extend (Sigma.mk i))).comp (f i)).comp (.ofMat (.pull (Sigma.mk i))), sum_induction _ (Lin.Map.act · (ball 0) ≤ ball 0)
    (fun _ _ a b => (act_add_le _ _ _).trans (sup_le a b)) (by simp) fun i _ => ?_, fun x i k => ?_⟩
  · grw [act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, h, map_ball_le]
  simp only [Lin.Map.sum_apply, Finset.sum_apply]
  rw [Fintype.sum_eq_single i fun j z => by simp [z]]; simp [sigma_mk_injective.extend_apply]

theorem len_act_lat_le {α β α' β' : Type} [Finite α] [Finite β] [Finite α'] [Finite β'] {u : K.Map α β} {w : K.Map α' β'} {F : K.Map α α'} {G : K.Map β' β} {X Y}
    (a : F.act (ball 0) ≤ ball 0) (c : G.act (ball 0) ≤ ball 0) (b : w.act (ball 0) ≤ ball 0) (le : F.image X ≤ Y) (ker : X ≤ ((G.comp w).comp F - u).ker) (θ) :
    len (u.act (lat X)) (ball θ) ≤ len (w.act (lat Y)) (ball θ) := by
  have k : u.act (lat X) ≤ G.act (w.act (lat Y)) := by
    simp only [Lin.Map.act, Lin.Map.image_le_iff] at a ⊢
    intro v m
    simp only [Lin.Map.mem_preimage, Lin.Map.mem_image]
    refine ⟨_, ⟨sub.onMap F v, ⟨sub.mono le ?_, Lin.Map.mem_preimage.1 (a m.2)⟩, rfl⟩, by simpa [sub_eq_zero] using sub.mono ker m.1⟩
    rw [Hom.map_image]; exact Lin.Map.mem_image.2 ⟨v, m.1, rfl⟩
  have t : G.act (ball θ) ≤ ball θ := by simpa [← act_twist] using twist_le_twist (le_refl θ) c
  replace b := (act_mono _ (lat_le_ball Y)).trans b
  have z : w.act (lat Y) ≲ ball θ := by within [b]
  exact (len_mono k t (z.act G)).trans (len_act_le _ _ _ z)

theorem depthRanks_le {σ τ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)] {f : ∀ a b, A.B → K.Map (σ a) (σ b)} {g : ∀ a b, A.B → K.Map (τ a) (τ b)} {X Y}
    (φ : ∀ a, K.Map (σ a) (τ a)) (ψ : ∀ a, K.Map (τ a) (σ a)) (p : ∀ a, (φ a).act (ball 0) ≤ ball 0) (q : ∀ a, (ψ a).act (ball 0) ≤ ball 0)
    (int : ∀ {a b s}, s ∈ A.hom a b → (g a b s).act (ball 0) ≤ ball 0)
    (maps : ∀ a, ∀ v ∈ (X : ∀ a, K.Sub (σ a)) a, φ a v ∈ (Y : ∀ a, K.Sub (τ a)) a) (e : ∀ a b, ∀ s ∈ A.hom a b, ∀ v ∈ X a, ψ b (g a b s (φ a v)) = f a b s v) :
    A.degrees.depthRanks f X ≤ A.degrees.depthRanks g Y := fun θ m => by
  obtain ⟨F, a, b⟩ := exists_blocks (φ <| m.src ·) (p <| m.src ·)
  obtain ⟨G, c, d⟩ := exists_blocks (ψ <| m.tgt ·) (q <| m.tgt ·)
  unfold Degrees.depthRanks
  have ker : Lin.Sub.sigma (X <| m.src ·) ≤ ((G.comp (blockMap fun i j => g (m.src i) (m.tgt j) (m.entry i j))).comp F - blockMap fun i j => f (m.src i) (m.tgt j) (m.entry i j)).ker := by
      intro v h
      rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero]; ext ⟨j, k⟩
      simp only [Lin.Map.comp_apply, d, blockMap_apply, b, ← Finset.sum_fn, map_sum, Finset.sum_apply]
      exact sum_congr rfl fun i _ => congrFun (e _ _ _ (m.mem i j) _ (Lin.Sub.mem_sigma.1 h i)) k
  have le : F.image (.sigma (X <| m.src ·)) ≤ .sigma (Y <| m.src ·) := Lin.Map.image_le_iff.2 fun v h => by simpa [b] using fun i => maps _ _ (Lin.Sub.mem_sigma.1 h i)
  have bound := blockMap_integral (f := fun i j => g (m.src i) (m.tgt j) (m.entry i j)) fun i j => int (m.mem i j)
  exact len_act_lat_le a c bound le ker θ

variable (Φ l) in
def _root_.SteinbergForms.Lifting.Piece.Tends (M : I → Piece K S) (x : ℝ) : Prop :=
  (∀ W, Tendsto (fun i => (M i).defect W) l (𝓝 0)) ∧ Tendsto (fun i => (M i).number Φ) l (𝓝 x)

theorem matMap_le {α β : Type} [Fintype α] [Fintype β] (a : α → β → IntegralOperators K) : (matMap a).act (ball 0) ≤ ball 0 := by
  grw [matMap, act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, blockMap_le, map_ball_le]

section
variable {σ τ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] [∀ a, Fintype (τ a)] {R : Lifting.Rep K A.degrees σ} {ρ : Action A.degrees τ (IntegralOperators K)}
  (u : ∀ a, Packing K (σ a) U) (e : ∀ a, τ a ≃ σ a)

variable (R ρ) in
def Packs : Prop := ∀ a b, ∀ s ∈ A.hom a b, ∀ w, matMap (ρ.act a b · · s) (w ∘ e a) = (u b).swap (R.act a b s ((u a).swap w)) ∘ e b

variable {u e} (h : Packs R ρ u e) {X : ∀ a, K.Sub (σ a)}
include h

theorem Packs.stable (s : R.Stable X) (o : ∀ a, On Uᶜ (X a)) : ρ.Stable fun a => (u a).sub (X a) := fun a b t m x y => Lin.Map.image_le_iff.2 fun v k => by
  have : (u a).swap (Pi.single (e a x) (v ())) ∈ X a := ((u a).mem_iff (o a)).2 (by
    rw [Packing.swap_swap, Lin.Sub.mem_pow]; intro i; rw [Pi.single_apply]; split; exacts [k, zero_mem _])
  refine Lin.Map.mem_preimage.2 ((congrArg (· ∈ _) (funext fun _ => (congrFun (h a b t m _) y).symm.trans ?_)).mp
    (Lin.Sub.mem_pow.1 (((u b).mem_iff (o b)).1 ((Rep.stable_iff.1 s).1 a b t m (Lin.Map.mem_image.2 ⟨_, this, rfl⟩))) (e b y)))
  rw [matMap_apply, Fintype.sum_eq_single x fun _ z => by simp [z, ← Pi.zero_def]]; simp

theorem Packs.depthRanks (bound : ∀ {a b s}, s ∈ A.hom a b → (R.act a b s).act (ball 0) ≤ ball 0) (s : R.Stable X) (o : ∀ a, On Uᶜ (X a)) : (ρ.part fun a => (u a).sub (X a)).depthRanks = A.degrees.depthRanks R.act X := by
  classical
  obtain ⟨π, int, eq⟩ : ∃ π : ∀ a, K.Map (τ a) (σ a), (∀ a, (π a).act (ball 0) ≤ ball 0) ∧ ∀ a v x, π a v (e a x) = val (proj ((u a).sub (X a))) (fun _ => v x) () :=
    ⟨fun a => matMap fun x y => if e a x = y then proj ((u a).sub (X a)) else 0, fun _ => matMap_le _, fun a v x => by
      rw [matMap_apply, Fintype.sum_eq_single x fun _ z => by simp [z]]; simp⟩
  have k a b t (m : t ∈ A.hom a b) v : matMap ((ρ.part fun a => (u a).sub (X a)).act a b · · t) v = (u b).swap (R.act a b t ((u a).swap (π a v))) ∘ e b := by
    rw [← h a b t m]; ext; simp only [matMap_apply, (h.stable s o).cuts.act, Function.comp, eq]; rfl
  have back a : ((Lin.Map.ofMat (.pull (e a))).comp (u a).swap).act (ball 0) ≤ ball 0 := by grw [act_comp, act_ofMat, Packing.swap, matMap_le, map_ball_le]
  refine (depthRanks_le (fun a => (u a).swap.comp (π a)) _ (fun a => ?_) back bound (fun a v _ => ((u a).mem_iff (o a)).2 ?_) fun a b t m v _ => by simp [k a b t m, Function.comp_def]).antisymm
    (depthRanks_le _ (fun a => (u a).swap.comp (.ofMat (.pull (e a).symm))) back (fun a => ?_) (fun _ => matMap_le _) (by simp) fun a b t m v x => ?_)
  · grw [act_comp, int, Packing.swap, matMap_le]
  · rw [Lin.Map.comp_apply, Packing.swap_swap, Lin.Sub.mem_pow, (e a).surjective.forall]
    exact fun x => eq a v x ▸ range_proj.le (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)
  · grw [act_comp, act_ofMat, map_ball_le, Packing.swap, matMap_le]
  rw [k a b t m, show π a _ = (u a).swap v from funext ((e a).surjective.forall.2 fun y => ?_)]; simp
  obtain ⟨z, -, q⟩ := Lin.Map.mem_image.1 (range_proj.ge (Lin.Sub.mem_pow.1 (((u a).mem_iff (o a)).1 x) (e a y)))
  rw [eq, Lin.Map.comp_apply]
  simpa using (congrFun (show val (proj _) (fun _ => (u a).swap v (e a y)) = fun _ => (u a).swap v (e a y) by
    rw [← q]; exact congr(val $(proj_idem (X := (u a).sub (X a))) z)) ())

theorem Packs.hasPart_iff (q : ℚ →+* IntegralOperators K) (small : ρ.Small S) (adic : R.IsAdic S) {X : I → ∀ a, K.Sub (σ a)} (s : ∀ i, R.Stable (X i)) (o : ∀ i a, On Uᶜ (X i a)) :
    ρ.HasPart Φ l (fun i a => (u a).sub (X i a)) x ↔ Piece.Tends Φ l (fun i => ⟨adic, s i⟩) x := by
  obtain ⟨D, E, deep, std⟩ := exists_deep A τ q
  have d i W : (ρ.part fun a => (u a).sub (X i a)).defect W = Piece.defect ⟨adic, s i⟩ W :=
    tendsto_nhds_unique_of_eventuallyEq (deep.tendsto_defect q _ W) ((adic.lattice (s i)).tends.defect W) ((eventually_ge_atTop 1).mono fun θ l => by
      dsimp only; rw [← Nets.defectOf_ranks, ← Nets.defectOf_ranks]
      simp only [(std θ l).2, h.depthRanks adic.integral (s i) (o i), ← (adic.lattice (s i)).ranks_cut (zero_le_one.trans l)]; rw [map_smul, div_eq_inv_mul]; rfl)
  have n i := congrArg Φ.number (h.depthRanks adic.integral (s i) (o i))
  exact ⟨fun k => ⟨fun W => (k.2.2 W).congr (d · W), k.2.3.congr n⟩, fun k => ⟨fun i => h.stable (s i) (o i), fun _ => small.restrict _,
    fun W => (k.1 W).congr (d · W |>.symm), k.2.congr (n · |>.symm)⟩⟩

end

variable {Y : Scheme n} {q : ℕ} [NeZero q] {γ : Y.Cut q} {σ : (Fin 2 → ℕ) → Type} [∀ a, Finite (σ a)] {R : Lifting.Rep K Y.nets.degrees σ} {X : ∀ a, K.Sub (σ a)}

theorem unit_mem {a b s} (m : s ∈ (Scheme.prod fun _ : Unit => Y).hom a b) : (Nets.pi.unit Y.nets).φ s ∈ Y.nets.hom (Function.curry a ()) (Function.curry b ()) := by
  simpa only [zero_add] using! (Nets.pi.unit Y.nets).mem_hom 0 m

variable (R) in
abbrev single : Lifting.Rep K (Scheme.prod fun _ : Unit => Y).degrees fun a => σ (Function.curry a ()) :=
  ⟨fun _ _ s => R.act _ _ ((Nets.pi.unit Y.nets).φ s), fun h k => (congrArg _ (map_add ..)).trans (R.act_add (unit_mem h) (unit_mem k)),
    fun h k => (congrArg _ (map_mul ..)).trans (R.act_mul (unit_mem h) (unit_mem k))⟩

theorem unit_single (s) {i} : (Nets.pi.unit Y.nets).φ (Nets.pi.single (fun _ => Y.nets) i s) = s := Nets.pi.unitHom_single Y.nets s

theorem stable_single (s : R.Stable X) : (single R).Stable fun _ => X _ :=
  Rep.stable_iff.2 ((Rep.stable_iff.1 s).imp (fun h _ _ _ m => h _ _ _ (unit_mem m)) fun h a => by simpa only [map_one] using h (Function.curry a ()))

theorem adic_single (h : R.IsAdic fun _ : Unit => γ.parts) : (single R).IsAdic (Scheme.parts fun _ => γ) :=
  { integral m := h.integral (unit_mem m)
    small i := (h.small i).imp fun _ k => ⟨k.1, fun a => by simp only [Nets.pi.parts_ϖ, map_one]; erw [unit_single]; exact k.2 _⟩ }

theorem tends_single (h : R.IsAdic fun _ : Unit => γ.parts) {X : I → ∀ a, K.Sub (σ a)} (s : ∀ i, R.Stable (X i)) :
    Piece.Tends (Scheme.number fun _ : Unit => γ) l (fun i => ⟨adic_single h, stable_single (s i)⟩) x ↔ Piece.Tends γ.number l (fun i => ⟨h, s i⟩) x := by
  refine and_congr (forall_congr' fun W => tendsto_congr fun i => ?_) (tendsto_congr fun i => ?_)
  · refine sum_equiv ((Equiv.curry ..).trans (.funUnique ..)) (by simp [Nets.window, Pi.le_def, Unique.forall_iff]) fun a _ => Fintype.sum_equiv (.punitProd _) _ _ fun ⟨_, k⟩ => ?_
    have (a : ℕ → _) (x : Fin n → _) (c : (Scheme.prod fun _ : Unit => Y).degrees.IsChain a x) : (stable_single (s i)).mod.homology a x =
        (s i).mod.homology (fun j => Function.curry (a j) ()) ((Nets.pi.unit Y.nets).φ <| x ·) := rfl
    refine (this _ _ (Nets.isChain ..)).trans (congrArg₂ ((s i).mod.homology (n := n)) (funext₂ fun _ _ => ?_) (funext fun j => unit_single (Y := Y) (i := ()) (Y.nets.x k j)))
    simp [Pi.single_apply]
  refine congrArg (limsup · _) (funext fun θ => congrArg (· / θ) (.trans (congrArg _ (funext fun m => ?_)) (((Scheme.exists_number n q).choose_spec γ).choose_spec.2 _).symm))
  suffices ∀ a b, (fun i => Function.curry (m.src i) ()) = a → (fun i => Function.curry (m.tgt i) ()) = b → ∀ k,
    Degrees.depthRanks _ (single R).act (fun _ => X i _) θ m = Y.nets.degrees.depthRanks R.act (X i) θ ⟨a, b, fun i j => (Nets.pi.unit Y.nets).φ (m.entry i j), k⟩ from
      this _ _ (funext fun _ => (zero_add _).symm) (funext fun _ => (zero_add _).symm) _
  rintro _ _ rfl rfl _; rfl

end SteinbergForms.Lifting.Field
