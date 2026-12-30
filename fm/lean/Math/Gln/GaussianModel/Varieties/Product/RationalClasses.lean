import Gln.GaussianModel.Varieties.Product.Omega

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function Marked
open GaussianFoundations (Site)
open Angles.Exact (halves)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [γ.HasSections]
  {X Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y T] {x y : Λ X γ}

theorem one_mem : (1 : Λ X γ) ∈ γ.rational X := (γ.cl_empty X).2 ▸ cl_mem (γ.regular_empty _)

theorem mul_mem (a : x ∈ γ.rational X) (b : y ∈ γ.rational X) : x * y ∈ γ.rational X := map_mem S (.mulRight ℝ y) (m := a) fun B h => map_mem S (.mulLeft ℝ _) (m := b) fun N k => by
  obtain ⟨_, r⟩ := k.flat.regular
  obtain ⟨s, q⟩ := h.flat.choose_spec X (e := .trans .inl halves.toEmbedding) (A := .range (halves ∘ .inr)) ((regular_copy (.trans .inr halves.toEmbedding) r.1).2 r)
    (liesOn_copy _ fun s => ⟨s, rfl⟩) (liesOn_copy _ (by simp))
  rw [((isCycle r).cl_copy X _).2] at q
  exact Set.mem_of_eq_of_mem (s := γ.rational X) q.symm (cl_mem s)

theorem inv_mem (a : x ∈ γ.rational X) (h : y * x = 1) : y ∈ γ.rational X := by
  obtain ⟨z, q⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℝ x).restrict fun _ => mul_mem a)
    (fun _ _ k => Subtype.ext ((IsUnit.of_mul_eq_one_right _ h).mul_left_cancel congr($(k).1))) ⟨1, one_mem⟩
  exact left_inv_eq_right_inv (c := z.1) h congr($(q).1) ▸ z.2

theorem ray_mem (t : ℤ) : ray X γ t ∈ γ.rational X := by
  have h (n) := cl_shift X (γ.regular_empty S (α := Unit)) le_rfl n
  have p (n : ℕ) := inv_mem (cl_mem (h n).1) ((h n).2.trans (γ.cl_empty X).2)
  obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
  exacts [p n, inv_mem (p n) (by simpa using ray_ray (-n) n (1 : Λ X γ))]

theorem cycle_mem {W : Problem S F Unit} (c : W.Countable) (h : γ.IsCycle W ∧ γ.cl X W = x) : x ∈ γ.rational X := Submodule.subset_span ⟨_, _, W, c, h⟩

theorem box_mem {y} (a : x ∈ γ.rational X) (b : y ∈ γ.rational Y) : Λ.box x y ∈ γ.rational _ := by
  rw [Λ.box_def]
  exact mul_mem (map_mem S (Λ.pull (X.fst Y)).toLinearMap (m := a) fun _ h => cycle_mem (h.countable.image _) (cl_inl X Y h.flat.regular.choose_spec))
    (map_mem S (Λ.pull (X.snd Y)).toLinearMap (m := b) fun _ h => cycle_mem (h.countable.image _) (cl_inr Y X h.flat.regular.choose_spec))

theorem pull_mem {σ : T.Iso S} {f : Map Y X} [f.Linear] [f.Moderate] (m : σ.IsMap f) (a : x ∈ γ.rational X) : Λ.pull f x ∈ γ.rational Y :=
  map_mem S (Λ.pull f).toLinearMap (m := a) fun _ h => have ⟨_, r⟩ := h.flat.regular; Set.mem_of_eq_of_mem (s := γ.rational Y) ((isCycle r).cl_reindex m).symm (cl_mem (r.reindex σ))

theorem models_all {J : Type} {m : J → S.Mark} {a c G} (h : γ.Models m a c G) : γ.all.Models m a c (γ.emb <| G ·) := ⟨h.1, fun s ε p =>
  Germs.isNear_iff.2 <| eventually_forall_of_seq fun v => ((Germs.isNear_iff.1 (h.2 s _ (half_pos p))).and
    ((((γ.tendsto_pair s v G).const_mul c).sub ((γ.all.tendsto_pair s v (γ.emb <| G ·)).const_mul c)).abs.eventually_le_const (u := ε / 2) (by erw [sub_self]; simpa))).mono fun _ h =>
      (abs_sub_le ..).trans ((add_le_add (h.1 _) h.2).trans_eq (add_halves ε))⟩

theorem push_mem {φ} (a : φ ∈ γ.rational (X.prod Y)) : Λ.push (X.snd Y) φ ∈ γ.rational Y := map_mem S (Λ.push (X.snd Y)).toLinearMap (m := a) fun W h => by
  obtain ⟨b, r⟩ := h.flat.regular
  have := r.1.to_subtype
  obtain ⟨M, H⟩ := (eventually_cl_pushed γ X Y).exists
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ kill => ?_
  have := ray_vanish' (ℓ := ℓ ∘ₗ (Λ.app (γ.cl (X.prod Y) W)).toLinearMap) (x := 1) ((eventually_ge_atTop (b + 1 + M)).mono fun a l => (Submodule.mem_dualAnnihilator _).1 kill _ ?_) 0
  · simpa [Λ.app_def] using this
  let m (w : W) : S.Mark := (w.1.1 <| .inl ·)
  let n (w : W) : T.Mark := (w.1.1 <| .inr ·)
  obtain ⟨c, ⟨G, model⟩, c0⟩ := ((γ.eventually_models m (a := fun _ => a) fun _ => Nat.cast_pos.2 (by omega)).and (eventually_gt_atTop 0)).exists
  have shows := shows_empty (models_all model)
  have eq : joint m Empty.elim some n Empty.elim (fun w k => evens (γ.emb (w.1.2 k))) = ((W.map γ.emb).map evens).map odds := by
    simp only [map_map]
    rw [joint, Sum.range_eq, Set.range_eq_empty, Set.empty_union, Problem.map, Set.image_eq_range]
    exact congrArg _ (funext fun _ => Prod.ext (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) rfl)
  have r₁ : γ.all.RegularFrom (b + 1) ((W.map γ.emb).map evens) := (regular_copy _ (r.1.image _)).2 (regularFrom_all r)
  have r₂ : γ.all.RegularFrom (b + 1) (((W.map γ.emb).map evens).map odds) := (regular_copy _ r₁.1).2 r₁
  rw [← eq] at r₂
  have rP : γ.all.RegularFrom (b + 1) (pushed some n (γ.emb <| G ·) fun w k => evens (γ.emb (w.1.2 k))) := ⟨Set.countable_range _, fun d k =>
    (nonpos_of_mul_nonpos_right ((shows.push _ _ _ d).2 fun v h => r₂.2 v (Sum.rec (fun i => (Nat.cast_le.2 (by omega)).trans (h (.inl i))) fun i => (k i).trans (h (.inr i)))) c0).antisymm γ.all.defect_nonneg⟩
  replace H := H _ _ _ shows l r₂ rP
  have copy (e x) : γ.emb (copyAlong e x) = copyAlong e (γ.emb x) := Marked.map_copyAlong γ.emb.toOpHom e x
  rw [show pushed some n (γ.emb <| G ·) (fun w k => evens (γ.emb (w.1.2 k))) = (pushed some n G fun w k => evens (w.1.2 k)).map γ.emb by
    rw [pushed, pushed, Problem.map_range]
    exact congrArg Set.range (funext fun k => Prod.ext rfl (funext fun _ => by cases k <;> simp [evens, odds, copy]))] at H rP
  have rQ : γ.RegularFrom (b + 1) (pushed some n G fun w k => evens (w.1.2 k)) := ⟨Set.countable_range _, fun a l => (defect_all γ ..).symm.trans (rP.2 a l)⟩
  erw [eq, ((isCycle r₁).cl_copy _ _).2, ((isCycle (regularFrom_all r)).cl_copy _ _).2, (isCycle r).cl_map _ γ.toAll, (isCycle rQ).cl_map _ γ.toAll] at H
  rw [Λ.app_def, ← cast_ray, ← cast_pull, ← cast_mul, ← cast_push, ← Λ.app_def] at H
  rw [mul_one]; exact (congrArg (· ∈ γ.rational Y) ((Λ.cast γ γ.all).injective ((map_smul ..).trans H))).mp (Submodule.smul_mem _ c (cl_mem rQ))

theorem app_mem {φ} (a : φ ∈ γ.rational (X.prod Y)) (b : x ∈ γ.rational X) : Λ.app φ x ∈ γ.rational Y := by
  simpa only [Λ.app_def, Λ.box_def, map_one, mul_one] using push_mem (mul_mem a (box_mem b one_mem))

theorem jets_mem {V : ℕ → ClassSpace X R} {v} (l : γ.LimCl V v) (h : ∀ i, ClassSpace.ord R ((X.prod X).O.sub (e.thick (γ.un S i))) = 1 - S.volAt (γ.n i) • CorrespondenceSpace.mult (V i)) :
    Λ.mult v ∈ γ.rational _ ∧ v ∈ γ.rational X :=
  have m := (Submodule.sub_mem_iff_right (γ.rational (X.prod X)) one_mem).1 (cycle_mem (Set.countable_range _) (cl_diagonal X l h))
  ⟨m, by simpa only [Λ.app_mult, mul_one] using app_mem m one_mem⟩

theorem Δ_mem : Λ.Δ X γ ∈ γ.rational _ := by
  obtain ⟨V, _, ⟨v, rfl⟩, l, h⟩ := exists_jets γ X
  have := mul_mem (box_mem (inv_mem (jets_mem l h).2 v.inv_mul) one_mem) (jets_mem l h).1
  rwa [Λ.box_def, map_one, mul_one, Λ.mult, ← Λ.push_pull_mul, show Λ.pull _ (Λ.pull _ _) = v⁻¹.1 from ((v⁻¹.1.lim.pull _).pull _).unique (Λ.lim _) (by simp [ClassSpace.pull_pull]), v.inv_mul] at this

theorem reduce_inl (i j) : Embedded.reduce (X := X.prod Y) (.X ⟨.inl i, j⟩) = (X.fst Y).ring (e.reduce (.X ⟨i, j⟩)) := MvPolynomial.aeval_X ..

theorem reduce_inr (i j) : Embedded.reduce (X := X.prod Y) (.X ⟨.inr i, j⟩) = (X.snd Y).ring (e'.reduce (.X ⟨i, j⟩)) := MvPolynomial.aeval_X ..

theorem isMap_swap : (swapIso T S).IsMap ((Y.snd X).pair (Y.fst X)) :=
  ⟨by
    rintro ⟨i | i, j⟩
    · exact (congrArg _ (reduce_inr i j)).trans ((Jets.pair_snd ..).trans (reduce_inl i j).symm)
    · exact (congrArg _ (reduce_inl i j)).trans ((Jets.pair_fst ..).trans (reduce_inr i j).symm), fun _ => Prod.ext (zero_add _) (add_zero _)⟩

variable (S) in
def middleIso : ((S.prod S).prod (S.prod S)).Iso ((S.prod S).prod (S.prod S)) :=
  ⟨.sumSumSumComm .., by rintro ((_ | _) | _ | _) <;> rfl, by rintro ((_ | _) | _ | _) <;> rfl⟩

variable (X) in
abbrev middle : Map ((X.prod X).prod (X.prod X)) ((X.prod X).prod (X.prod X)) := ((X.fst X).prodMap (X.fst X)).pair ((X.snd X).prodMap (X.snd X))

theorem isMap_middle : (middleIso S).IsMap (middle X) :=
  ⟨by
    rintro ⟨(i | i) | i | i, j⟩
    on_goal 1 => refine (congrArg _ ((reduce_inl (S := S.prod S) (T := S.prod S) (X := X.prod X) (Y := X.prod X) (Sum.inl i : S.ι ⊕ S.ι) j).trans (congrArg _ (reduce_inl (X := X) (Y := X) i j)))).trans ((Jets.pair_fst ..).trans ((Jets.pair_fst ..).trans ?_))
    on_goal 2 => refine (congrArg _ ((reduce_inr (S := S.prod S) (T := S.prod S) (X := X.prod X) (Y := X.prod X) (Sum.inl i : S.ι ⊕ S.ι) j).trans (congrArg _ (reduce_inl (X := X) (Y := X) i j)))).trans ((Jets.pair_snd ..).trans ((Jets.pair_fst ..).trans ?_))
    on_goal 3 => refine (congrArg _ ((reduce_inl (S := S.prod S) (T := S.prod S) (X := X.prod X) (Y := X.prod X) (Sum.inr i : S.ι ⊕ S.ι) j).trans (congrArg _ (reduce_inr (X := X) (Y := X) i j)))).trans ((Jets.pair_fst ..).trans ((Jets.pair_snd ..).trans ?_))
    on_goal 4 => refine (congrArg _ ((reduce_inr (S := S.prod S) (T := S.prod S) (X := X.prod X) (Y := X.prod X) (Sum.inr i : S.ι ⊕ S.ι) j).trans (congrArg _ (reduce_inr (X := X) (Y := X) i j)))).trans ((Jets.pair_snd ..).trans ((Jets.pair_snd ..).trans ?_))
    all_goals exact .symm ((MvPolynomial.aeval_X ..).trans (by first | exact congrArg (· ⊗ₜ[Qbar] (1 : (X.prod X).A)) (MvPolynomial.aeval_X ..) | exact congrArg ((1 : (X.prod X).A) ⊗ₜ[Qbar] ·) (MvPolynomial.aeval_X ..))),
    fun g => Prod.ext (Prod.ext (show _ + 0 + (0 + 0) = _ by rw [add_zero, add_zero, add_zero]; rfl) (show 0 + 0 + (_ + 0) = _ by rw [add_zero, add_zero, zero_add]; rfl))
      (Prod.ext (show 0 + _ + (0 + 0) = _ by rw [add_zero, add_zero, zero_add]; rfl) (show 0 + 0 + (0 + _) = _ by rw [add_zero, zero_add, zero_add]; rfl))⟩

variable {φ ψ : Λ (X.prod X) γ}

theorem pull_middle (φ ψ : Λ (X.prod X) γ) : Λ.pull (middle X) (Λ.box φ ψ) = Λ.tensor φ ψ :=
  ((φ.lim.box ψ.lim).pull _).unique ((φ.lim.pull _).mul (ψ.lim.pull _)) fun _ => by simp [ClassSpace.cross_eq_mul, ClassSpace.pull_mul, ClassSpace.pull_pull]

theorem transpose_mem (a : φ ∈ γ.rational _) : Λ.transpose φ ∈ γ.rational _ := pull_mem isMap_swap a

theorem comp_mem (a : φ ∈ γ.rational _) (b : ψ ∈ γ.rational _) : Λ.comp φ ψ ∈ γ.rational _ := by
  simpa only [pull_middle, Λ.app_tensor, Λ.transpose_Δ, Λ.comp_Δ] using app_mem (pull_mem isMap_middle (box_mem Δ_mem a)) b

end GaussianVarieties.Product
