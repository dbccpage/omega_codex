import Gln.GaussianModel.Varieties.Product.Slices

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent TensorProduct Module Function MulOpposite Marked
open Fintype (card)

variable {S T : Blocks} {F R V V' E E' α J K L : Type} [OpField F] [OpField R] [Algebra Qbar R] [Fintype α] [DecidableEq α] {n : ℕ}
  [AddCommGroup V] [Module R V] [Module Qbar V] [IsScalarTower Qbar R V] [AddCommGroup E] [Module R E]
  [AddCommGroup V'] [Module R V'] [Module Qbar V'] [IsScalarTower Qbar R V'] [AddCommGroup E'] [Module R E']

def Frame.hom (Φ : Frame T R V E) (n : ℕ) (h : T.ι → ℤ) (A : (T.ι → ℤ) → Submodule R (α → E)) : ℝ :=
  Omega.hom (fun i => (Φ.mul (Omega.axis T n i)).compLeft α) fun U => A fun k => h k + U.card * (T.units n k : ℕ)

theorem Frame.close [Finite K] (Φ : Frame T R V E) (Ψ : Frame T R V' E') {x : Marked R R J V} {y : Marked R R J V'} [FinDim R x.top] [FinDim R y.top]
    (hx : ∀ c v, x.act (op (algebraMap Qbar R c)) v = c • v) (hy : ∀ c v, y.act (op (algebraMap Qbar R c)) v = c • v) {s : Finset J} {w c ε : ℝ}
    (near : ∀ (β : Type) [Fintype β] (Q : Conds J R β), Q.Uses s → |x.dim Q / w - c * y.dim Q| ≤ ε * card β) {j : K → _} (hj : ∀ k, j k ∈ s.insertNone) (M) (f : K → α → R) (n h) :
    |rdim R (Φ.part h x j M f) / w - c * rdim R (Ψ.part h y j M f)| ≤ ε * (card α * finrank Qbar (T.sections h)) ∧
      |Φ.hom n h (Φ.part · x j M f) / w - c * Ψ.hom n h (Ψ.part · y j M f)| ≤
        ε * (3 * card α * ∑ U : Finset (Fin (T.width + 1)), (finrank Qbar (T.sections fun k => h k + U.card * (T.units n k : ℕ)) : ℝ)) := by
  have all {ι : Type} [Fintype ι] (h : ι → _) : |rdim R (Submodule.pi .univ fun i => Φ.part (h i) x j M f) / w - c * rdim R (Submodule.pi .univ fun i => Ψ.part (h i) y j M f)| ≤
      ε * card (Σ i, T.Index (h i) × α) := by
    obtain ⟨Q, u, H⟩ := exists_conds h (κ := Empty) nofun hj M f
    rw [H Φ x hx _ (by simp), H Ψ y hy _ (by simp)]; exact near _ Q u
  refine ⟨by simpa [GaussianVarieties.rdim_pi_univ_eq_sum, mul_comm] using all fun _ : Unit => h, ?_⟩
  let d (U : Finset (Fin (T.width + 1))) (k) := h k + U.card * (T.units n k : ℕ)
  obtain ⟨Q, u, H⟩ := exists_conds d (fun U U' : Finset _ => ∑ i ∈ U, if U.erase i = U' then RamanujanBound.Koszul.sign i U • Omega.axis T n i else 0) hj M f
  have key {V E : Type} [AddCommGroup V] [Module R V] [Module Qbar V] [IsScalarTower Qbar R V] [AddCommGroup E] [Module R E] (Φ : Frame T R V E) (x : Marked R R J V)
      [FinDim R x.top] (hx : ∀ c v, x.act (op (algebraMap Qbar R c)) v = c • v) :
      Φ.hom n h (Φ.part · x j M f) = 2 * x.dim Q - rdim R (Submodule.pi .univ fun i => Φ.part (d i) x j M f) := by
    let D := Jets.kos fun i => (Φ.mul (Omega.axis T n i)).compLeft α
    rw [← H Φ x hx (Submodule.pi .univ (fun i => Φ.part (d i) x j M f) ⊓ D.ker) fun t => .and (by simp) (funext_iff.trans (forall_congr' fun U => funext_iff.trans (forall_congr' fun a => Eq.congr_left ?_)))]
    · rw [Frame.hom, Omega.hom, Omega.homology]; linarith [realModuleDim_inf_ker_add_map D (.pi .univ fun i => Φ.part (d i) x j M f)]
    obtain ⟨m, e⟩ : ∃ m : T.Ring →+ End R E, Φ.mul = m := ⟨.mk' Φ.mul fun a b => LinearMap.ext fun t => sub_eq_zero.1 (Φ.inj fun φ => by
      simp [show LinearMap.mulRight Qbar (a + b) = .mulRight Qbar a + .mulRight Qbar b from LinearMap.ext fun _ => mul_add .., LinearMap.comp_add]), rfl⟩
    simp only [e, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    simp [D, Jets.kos_apply, e, apply_ite m, DFunLike.ite_apply, -zsmul_eq_mul]
  have A := abs_le.1 (all d)
  have B := abs_le.1 (near _ Q u)
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_mul] at A B
  rw [key Φ x hx, key Ψ y hy, abs_le, sub_div, mul_div_assoc]
  constructor <;> linarith

theorem mem_mark {m : (S.prod T).Mark} {u t} : t ∈ ((S.prod T).marked R u).mark m ↔ ∀ φ : Dual Qbar T.Ring,
    (∀ y ∈ (Blocks.Mark.ideal (S := T) (m <| .inr ·) (u ∘ .inr)).map T.reduce, φ y = 0) → (Frame.prod S T R).c φ t ∈ (S.marked R (u ∘ .inl)).mark (m <| .inl ·) := by
  refine (mem_tens (R := R)).trans (.trans (forall_congr' fun μ => ?_) (forall_comm.trans (forall_congr' fun φ => forall_comm.trans (imp_congr_right fun _ => (mem_tens (R := R)).symm))))
  obtain ⟨f, e⟩ := (iso S T).surjective (left μ t)
  simp only [Frame.prod_c, LinearMap.comp_apply, left_over, ← e]
  exact iso_mem_mark.trans mem_twoSided

theorem sections_eq (g) : ((S.prod T).sections g).baseChange R = (Frame.prod S T R).times (g ∘ .inr) ((S.sections (g ∘ .inl)).baseChange R) := Submodule.ext fun t => by
  refine (mem_tens (R := R)).trans ((forall_congr' fun μ => mem_sections).trans (forall_comm.trans (.trans (forall_congr' fun φ => ?_) (Frame.mem_times ..).symm)))
  simp only [← left_over (R := R)]
  exact forall_and.trans (.and (mem_tens (R := R)).symm ⟨fun h z => left_ext fun μ => (h μ z).trans (map_zero _).symm, fun h μ z => (congrArg _ (h z)).trans (map_zero _)⟩)

variable (m : J → S.Mark) (l : L → S.Mark) (j : K → Option J) (r : K → T.Mark)

def joint (ν : L → F) (f : K → α → F) : Problem (S.prod T) F α := .range fun k : L × α ⊕ K =>
  (k.elim (fun k => (l k.1).sum .zero) fun k => ((j k).elim .zero m : S.Mark).sum (r k), k.elim (fun k a => if a = k.2 then evens (ν k.1) else 0) fun k a => odds (f k a))

def pushed (G : Option J → F) (f : K → α → F) : Problem T F α := .range fun k : α ⊕ K =>
  (k.elim (fun _ => .zero) r, k.elim (fun k a => if a = k then evens (G none) else 0) fun k a => odds (f k a) * evens ((j k).elim 1 (G ·)))

theorem mul_tmul {A : Type} [CommRing A] [Algebra Qbar A] (v : R ⊗[Qbar] A) (a b : R) : v * a ⊗ₜ 1 * b ⊗ₜ 1 = v * (a * b) ⊗ₜ 1 := by simp [mul_assoc]

def space (u : S.ι → ℕ) (g : S.ι → ℤ) (ν : L → R) : Marked R R J (R ⊗[Qbar] S.Ring) :=
  (((S.marked R u).along odds).reindex m).restrict ((S.sections g).baseChange R ⊓ ⨅ k, ((S.marked R u).mark (l k)).comap (.mulRight R (evens (ν k) ⊗ₜ 1))) fun c v h =>
    ⟨Blocks.mul_mem_baseChange _ h.1, (Submodule.mem_iInf _).2 fun k => show v * odds c.unop ⊗ₜ 1 * evens _ ⊗ₜ 1 ∈ (S.marked R u).mark _ by
      rw [mul_tmul, commute_halves, ← mul_tmul]; exact Blocks.mul_mem_baseChange _ ((Submodule.mem_iInf _).1 h.2 k)⟩

instance (u g) (ν : L → R) : FinDim R (space m l u g ν).top := finDim_inf

theorem mem_space {u g} {ν : L → R} {v} : v ∈ (space m l u g ν).top ↔ v ∈ (S.sections g).baseChange R ∧ ∀ k, v * evens (ν k) ⊗ₜ 1 ∈ (S.marked R u).mark (l k) :=
  and_congr_right' (Submodule.mem_iInf _)

theorem mem_sol {W : Problem S R α} {u g x} : x ∈ W.sol u g ↔ (∀ a, x a ∈ (S.sections g).baseChange R) ∧ ∀ c ∈ W, ∑ a, x a * c.2 a ⊗ₜ 1 ∈ (S.marked R u).mark c.1 := Problem.mem_sol

theorem sol_pushed (G : Option J → R) (f : K → α → R) {u} (pos : ∀ i, 0 < u i) (h) :
    (pushed j r G f).sol u h = (Frame.self T R).part h (ofTuple G) j (fun k => ((r k).ideal u).map T.reduce) f := Submodule.ext fun t => by
  have A (φ) (x : R ⊗[Qbar] T.Ring) (c) : right φ (x * c ⊗ₜ 1) = right φ x * c := x.inductionOn (by simp) (by simp +contextual [add_mul])
  have B (k v) : v ∈ (ofTuple G).cond k ↔ v * evens (k.elim 1 (G ·)) = 0 := k.rec (by simp) fun _ => .rfl
  simp only [mem_sol, pushed, Set.forall_mem_range, Sum.forall, Frame.mem_part, Sum.elim_inl, Sum.elim_inr, Blocks.mark_zero pos, forall_and, ← and_assoc]
  refine .and (and_comm.trans (.and (forall_congr' fun a => ?_) (by simp only [mem_baseChange, Submodule.mem_dualAnnihilator]; rfl))) (forall_congr' fun k => mem_baseChange.trans ?_)
  · rw [← Submodule.baseChange_bot, mem_baseChange]; simp [ite_tmul, A]
  · simp only [Submodule.mem_dualAnnihilator, map_sum, A, B, Finset.sum_mul, ← mul_assoc]; rfl

theorem prod_mul (φ t) (c : R) : (Frame.prod S T R).c φ (t * c ⊗ₜ 1) = (Frame.prod S T R).c φ t * c ⊗ₜ 1 := t.inductionOn (by simp) (by simp +contextual [add_mul])

theorem sol_joint (ν : L → R) (f : K → α → R) {u} (pos : ∀ i, 0 < u i) (g) : (joint m l j r ν f).sol u g =
    (Frame.prod S T R).part (g ∘ .inr) (space m l (u ∘ .inl) (g ∘ .inl) ν) j (fun k => ((r k).ideal (u ∘ .inr)).map T.reduce) f := Submodule.ext fun t => by
  have B (k : Option J) : (space m l (u ∘ .inl) (g ∘ .inl) ν).cond k = (S.marked R (u ∘ .inl)).mark (k.elim .zero m) := k.rec (Blocks.mark_zero fun _ => pos _).symm fun _ => rfl
  simp only [mem_sol, joint, Set.forall_mem_range, Sum.forall, Frame.mem_part, Sum.elim_inl, Sum.elim_inr, ← and_assoc, mem_mark, map_sum, prod_mul, sections_eq, Frame.mem_times,
    Blocks.Mark.sum, mem_space, B]
  refine and_congr_left' ?_
  simp [Blocks.Mark.map_zero (S := T) (u := u ∘ .inr) fun _ => pos _, ite_tmul, -Frame.prod_c, -Blocks.marked_mark]
  exact ⟨fun h a φ => ⟨⟨(h.1 a φ).1, (h.2 · a φ)⟩, (h.1 a φ).2⟩, fun h => ⟨fun a φ => (h a φ).imp_left (·.1), fun k a φ => (h a φ).1.2 k⟩⟩

def module (W : Problem S R α) (u : S.ι → ℕ) : Jets.GradedSubspaceAction (fun g => ((S.var Qbar).deg g : Set (S.var Qbar).A)) R (α → R ⊗[Qbar] S.Ring) :=
  ⟨W.sol u, Omega.mul R α (A := S.Ring), fun d m => Omega.mul_mem_sol m d fun _ => rfl, fun _ => FinDim.ne_top⟩

theorem defect_eq_hom {A G σ : Type} [CommRing A] [AddCommGroup G] [LinearOrder σ] {forms : G → Set A} (P : Jets.GradedSubspaceAction forms R E) (x : σ → A) (w g) :
    P.defect x (fun _ => w) g = Omega.hom (P.act <| x ·) fun U => P.deg (g + U.card • w) := by simp only [← Finset.sum_const]; rfl

theorem homology_eq (W : Problem S R α) (g) :
    W.homology (S.units n) g = Omega.hom (Omega.mul R α <| Omega.axis S n ·) fun U => W.sol (S.units n) fun k => g k + U.card * (S.units n k : ℕ) := by
  simpa only [Omega.terms, Omega.rows_inf, show W.map id = W from Set.image_id W, funext fun U => Omega.terms.eq_1 n (Omega.solutions n id W) g U] using Omega.homology_eq (n := n) (g := g) W id

theorem defect_module (W : Problem S R α) (g) : (module W (S.units n)).defect (Omega.axis S n) (fun _ => (S.embedded Qbar).unit (S.units n)) g = W.homology (S.units n) g :=
  (defect_eq_hom ..).trans (homology_eq W g).symm

variable (S T) in
theorem exists_axes : letI P (j a b) := ∀ n, Omega.axis (S.prod T) n j = iso S T (Omega.axis S n a ⊗ₜ 1) * iso S T (1 ⊗ₜ Omega.axis T n b)
    (∃ s : _ → _ × _, ∀ j, P j (s j).1 (s j).2) ∧ ∀ a b, ∃ j, P j a b := by
  suffices key : ∀ {j a b}, S.axis a = ((S.prod T).axis j <| .inl ·) → T.axis b = ((S.prod T).axis j <| .inr ·) →
      ∀ n, Omega.axis (S.prod T) n j = iso S T (Omega.axis S n a ⊗ₜ 1) * iso S T (1 ⊗ₜ Omega.axis T n b) from
    ⟨⟨fun j => (surjInv S.axis_surjective ((S.prod T).axis j <| .inl ·), surjInv T.axis_surjective ((S.prod T).axis j <| .inr ·)), fun _ => key (surjInv_eq S.axis_surjective _) (surjInv_eq T.axis_surjective _)⟩,
      fun a b => ((S.prod T).axis_surjective (Sum.rec (S.axis a) (T.axis b))).imp fun j e => key (by rw [e]) (by rw [e])⟩
  intro j a b ha hb n
  rw [← map_mul, Omega.axis, ← iso_reduce]
  refine congrArg _ (.trans ?_ congr($((S.embedded Qbar).prodReduce_inl (T.embedded Qbar) _) * $((S.embedded Qbar).prodReduce_inr (T.embedded Qbar) _)))
  rw [← map_mul]
  refine congrArg _ ?_
  simp only [Blocks.axes, ha, hb, map_prod, map_pow, MvPolynomial.rename_X, Fintype.prod_sum_type]; rfl

theorem hom_le (W : Problem (S.prod T) R α) (g h) {ε : ℝ} (H : ∀ (U : Finset (Fin (T.width + 1))), ∀ q ≤ (S.prod T).width + 1,
    W.homology ((S.prod T).units n) (fun k => Sum.elim g h k + (k.elim (fun _ => q) fun _ => q + U.card : ℕ) * ((S.prod T).units n k : ℕ)) ≤ ε) :
    (Frame.prod S T R).hom n h (fun h => W.sol ((S.prod T).units n) (Sum.elim g h)) ≤ Jets.loss (Fin ((S.prod T).width + 1)) 1 * (2 ^ card (Fin (T.width + 1)) * ε) := by
  obtain ⟨s, e⟩ := (exists_axes S T).1
  have r {a b x y} (k : x ∈ S.sections a) (l : y ∈ T.sections b) : (module W ((S.prod T).units n)).Raises (Sum.elim a b) (iso S T (x ⊗ₜ y)) :=
    Jets.GradedSubspaceAction.raises _ ((sections_prod _).ge ⟨_, Submodule.apply_mem_map₂ (TensorProduct.mk ..) k l, rfl⟩)
  refine .trans (le_of_eq ?_) ((module W _).defect_le (c := 1) (g := Sum.elim g h) (fun j => Jets.GradedSubspaceAction.raises _ ((((S.prod T).embedded Qbar).axes ((S.prod T).units n)).mem j))
    (fun i => r (S.var Qbar).one_mem (((T.embedded Qbar).axes (T.units n)).mem i)) (fun j => ⟨(s j).2, _, ?_, (pow_one _).trans ((e j n).trans (mul_comm ..))⟩)
    fun U q l => ((defect_module (n := n) W _).trans (congrArg (W.homology _ ·) (funext ?_))).trans_le (H U q (by simpa using l)))
  · rw [defect_eq_hom]
    exact congrArg (Omega.hom _) (funext fun U => congrArg (W.sol _) (funext (Sum.rec (fun k => show g k = g k + U.card * 0 by simp) fun _ => rfl)))
  · convert r (x := Omega.axis S n (s j).1) (y := 1) (((S.embedded Qbar).axes (S.units n)).mem (s j).1) (T.var Qbar).one_mem using 1
    exact (congrArg (· - _) (one_nsmul _)).trans (funext (Sum.rec (fun k => sub_zero ((S.units n k : ℕ) : ℤ)) fun k => sub_self ((T.units n k : ℕ) : ℤ)))
  · rw [Finset.sum_const]
    rintro (k | k)
    · exact show g k + U.card * 0 + q * (S.units n k : ℕ) = g k + q * (S.units n k : ℕ) by ring
    · exact show h k + U.card * (T.units n k : ℕ) + q * (T.units n k : ℕ) = h k + (q + U.card) * (T.units n k : ℕ) by ring

end GaussianVarieties.Product
