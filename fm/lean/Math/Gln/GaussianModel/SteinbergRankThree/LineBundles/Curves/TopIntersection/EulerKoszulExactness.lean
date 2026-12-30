import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Basic

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open CategoryTheory Finset NefGradedModule
universe u
variable {M : Weights} {R : Type u} [Ring R] {P : NefGradedModule M R} {n : ℕ} {w w' : Finset (Fin n) → M.nef} {s : Fin n → M.S}

theorem Fits.homotopy (h : Fits w s) (h' : Fits w' s) {i r} (k : ∀ {I}, i ∉ I → r ∈ M.sec (w' I - w (insert i I))) {x} (z : kos P w s x = 0) :
    (fun I => P.act _ _ (s i * r) (x I)) ∈ LinearMap.range (kos P w' s) := by
  refine ⟨fun I => if i ∈ I then 0 else sign I i • P.act _ _ r (x (insert i I)), funext fun I => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : _ → _ → _, ∀ r J, P.act (w J) (w' I) r (x J) = y r J := ⟨_, fun _ _ => rfl⟩
  rw [kos_apply]
  by_cases m : i ∈ I
  · rw [sum_eq_single_of_mem i m fun j _ o => by simp [m, o.symm]]
    simp [P.act_act (h' m) (k (I.notMem_erase i)), e, m, sign_erase m, smul_smul]
  · have z := congr(sign I i • P.act _ (w' I) r ($z (insert i I)))
    simp only [kos_apply, sum_insert m, map_add, map_zsmul, P.act_act (k m) (h (mem_insert_self i I)), e, Pi.zero_apply, map_zero, smul_zero] at z
    simp only [erase_insert m, sign_insert m, lt_irrefl, ite_false, smul_add, smul_smul, sign_mul_self, one_smul] at z
    rw [e, mul_comm, eq_neg_of_add_eq_zero_left z, map_sum, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j l => ?_
    have o : i ≠ j := by grind
    have t : i ∉ I.erase j := by simp [m]
    simp only [t, ite_false, map_zsmul, P.act_act (h' l) (k t), P.act_act (k m) (h (mem_insert_of_mem l)), e, sign_erase l, smul_smul]
    obtain l | l := o.lt_or_gt <;> simp [l, l.not_gt, mul_comm, erase_insert_of_ne o]

variable (P w) in
@[reducible] def below (k : ℕ) : NefGradedModule M R where
  obj c := part P (w · + c) (· < k)
  act a b r := (LinearMap.pi fun I => P.act (w I + a) (w I + b) r ∘ₗ .proj I).restrict (by simp +contextual)
  act_one _ _ := by ext; simp
  act_add h k _ := Subtype.ext (funext fun _ => P.act_add (by simpa) (by simpa) _)
  act_act h k _ := Subtype.ext (funext fun _ => P.act_act (by simpa) (by simpa) _)

theorem Fits.add (h : Fits w s) (c) : Fits (w · + c) s := fun m => by simpa using h m

variable (P) in
def Fits.step (h : Fits w s) (k : ℕ) : below P w k ⟶ below P w (k + 1) where
  app c := (kos P (w · + c) s).restrict fun x m => ((map_part (q := (· < k + 1)) (by simp)).le ⟨x, m, rfl⟩).1
  comm {a b r} m x := Subtype.ext <| funext fun I => by
    change kos P _ s (fun I => P.act (w I + a) (w I + b) r (x.1 I)) I = P.act _ _ r (kos P _ s x.1 I)
    simp only [kos_apply, map_sum, map_zsmul]
    exact sum_congr rfl fun i k => congrArg _ (P.act_comm (h.add a k) (by simpa) (by dsimp only; abel) _)

@[reducible] def family {ι : Type} (P : ι → NefGradedModule M R) : NefGradedModule M R where
  obj a := ∀ i, (P i).obj a
  act a b r := .pi fun i => (P i).act a b r ∘ₗ .proj i
  act_one _ _ := by ext; simp
  act_add h k _ := funext fun _ => act_add _ h k _
  act_act h k _ := funext fun _ => act_act _ h k _

variable [Length R]

theorem regular_family {ι : Type} [Fintype ι] {P : ι → NefGradedModule M R} (p : ∀ i, (P i).Regular) : (family P).Regular := .of_tower fun {n w s} k => by
  classical
  let u (i) : family P ⟶ P i := ⟨fun _ => .proj i, fun _ _ => rfl⟩
  let v (i) : P i ⟶ family P := ⟨fun a => .single R (fun i => (P i).obj a) i, fun {a b r} _ x => funext fun j =>
    (Pi.apply_single (fun i => (P i).act a b r) (by simp) i x j).symm⟩
  refine (Almost.iSup fun i => (((p i).tower k).map (onPi w (v i))).right ((map_swap (Fits.comm k.fits _)).trans_le LinearMap.map_le_range)).left fun x m => ?_
  rw [show x = ∑ i, onPi w (v i) (onPi w (u i) x) by ext; simp [u, v]]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, by simpa [LinearMap.mem_ker.1 m] using congr($(Fits.comm k.fits (u i)) x).symm, rfl⟩

theorem exact_of_net {K : ℕ → NefGradedModule M R} (d : ∀ k, K k ⟶ K (k + 1)) (r : ∀ k, (K k).Regular) (i : ∀ a, Function.Injective ((d 0).app a))
    (z : ∀ k a, (d k).range.obj a ≤ (d (k + 1)).ker.obj a) {ν : M.nef} (t : M.IsNet ν s)
    (h : ∀ k a j, ∀ x ∈ (d (k + 1)).ker.obj a, (K _).act a _ (s j) x ∈ (d k).range.obj (a + ν)) (k a) : (d (k + 1)).ker.obj a ⊑ (d k).range.obj a := by
  have e {k} (p : (d k).range.quot.Regular) (a) : (d (k + 1)).ker.obj a ⊑ (d k).range.obj a := by
    refine nonpos_iff_eq_zero.1 ((len_mono (le_iInf fun j => ?_)).trans (p.injective (a := a) (b := a + ν) (s := s) (by simpa)).le)
    rintro _ ⟨x, m, rfl⟩
    exact (Sub.quot_act _ (by simpa using M.net_mem t j) x).trans ((Submodule.Quotient.mk_eq_zero _).2 (h k a j x m))
  refine e ?_ a
  induction k with
  | zero => exact (r _).coker (r _) _ fun a => by rw [LinearMap.ker_eq_bot.2 (i a), len_bot]
  | succ k p =>
    let u : (d k).range.quot ⟶ K (k + 1 + 1) := ⟨fun a => Submodule.liftQ _ _ (z k a), fun m =>
      (Submodule.Quotient.mk_surjective _).forall.2 fun x => by rw [Sub.quot_act _ m]; exact (d _).comm m x⟩
    rw [← show u.range = (d (k + 1)).range from Sub.ext (funext fun _ => Submodule.range_liftQ ..)]
    exact p.coker (r _) u fun a => (congrArg len (Submodule.ker_liftQ ..)).trans (e p a)

theorem euler_of_generates (p : P.Regular) (f : ∀ a, P.length a ≠ ⊤) {μ : Fin n → M.Λ} (m : ∀ i, s i ∈ M.sec (μ i)) {o c J}
    (e : ∀ I, (w I).1 = o + ∑ i ∈ I, μ i) (g : M.Generates c J)
    (k : ∀ q ∈ J, (∃ i, (s i, μ i) = q) ∨ ∀ a b : M.nef, ∀ r ∈ M.sec (b - a - q.2), P.act a b (q.1 * r) = 0) :
    ∑ I, (-1) ^ (n - #I) * P.hilbert (w I) = 0 := by
  have h : Fits w s := fun k => by simpa [e, k] using m _
  obtain ⟨g, ν, -, _, t, net, l⟩ := g
  lift ν to M.nef using M.net_nef net
  have z (a) {x} (z : kos P (w · + a) s x = 0) (j) : (fun I => P.act _ _ (t j) (x I)) ∈ LinearMap.range (kos P (w · + (a + ν)) s) := by
    let F : M.sec ν →+ ∀ I, P.obj (w I + (a + ν)) := .mk' (fun r I => P.act _ _ r (x I)) fun _ _ => funext fun _ => P.act_add (by simp) (by simp) _
    let S := ((LinearMap.range (kos P _ s)).toAddSubmonoid.comap F).map (M.sec ν).subtype
    suffices t j ∈ S from let ⟨_, m, e⟩ := this; e ▸ m
    refine (?_ : Submodule.toAddSubmonoid _ ≤ S) (l j)
    simp only [Submodule.iSup_toAddSubmonoid, iSup_le_iff]
    rintro q o _ ⟨r, v, rfl⟩
    refine ⟨⟨q.1 * r, by simpa using M.mul_mem (g q o) v⟩, ?_, rfl⟩
    obtain ⟨i, rfl⟩ | k := k q o
    · exact Fits.homotopy (h.add a) (h.add _) (fun m => by convert (v : r ∈ M.sec _) using 2; simp [e, m]; congr 1; abel) z
    · exact ⟨0, (map_zero _).trans (funext fun I => congr($(k (w I + a) (w I + (a + ν)) r (by simpa using v)) (x I)).symm)⟩
  have x := exact_of_net (h.step P) (fun k => ?_) (fun a x y _ => by ext I; rw [x.2 I (by simp), y.2 I (by simp)])
    (by rintro k a _ ⟨x, rfl⟩; exact Subtype.ext (Fits.kos_kos (h.add a) _)) net (fun k a j x m => ?_) n 0
  · refine .trans (by simp) (Fits.euler (h.add 0) f (((x.map (Submodule.subtype _)).left fun y m => ?_).right ?_))
    · exact ⟨⟨y, fun I o => (o (Nat.lt_succ_of_le (card_finset_fin_le I))).elim⟩, Subtype.ext m, rfl⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨_, rfl⟩
  · refine (regular_family fun I => p.shift (w I)).of_retract ⟨fun _ => Submodule.subtype _, fun _ _ => rfl⟩
      ⟨fun _ => .codRestrict _ (.pi fun I => if #I < k then .proj I else 0) fun x I (o : ¬_) => by simp [o], fun _ x => ?_⟩ ?_
    · ext I; by_cases o : #I < k <;> simp [o]
    · ext a x I; by_cases o : #I < k <;> simp [o, mem_part.1 x.2 I]
  · obtain ⟨y, m, e⟩ := (map_part (p := (· < k)) (by simp)).ge ⟨((below P w (k + 1)).act a (a + ν) (t j) x).2, z a (congrArg Subtype.val m) j⟩
    exact ⟨⟨y, m⟩, Subtype.ext e⟩

end SteinbergRankThree.Bundles.Curves.RegularModule
