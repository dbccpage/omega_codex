import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactnessDefect
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.TensorExactness
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Units

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Module Variety Matrix
variable {k : Type} [Field k] [Ground k] {X ι κ μ V G Γ : Type} [Variety k X] [AddCommGroup V] [Module k V] [Fintype ι] [Finite κ] [Finite μ]
  [Field G] [LinearOrder G] [IsStrictOrderedRing G] [AddCommGroup Γ] {R : PrePoint X V} {K : X → Submodule k (ι → k)} {P : VPoint X V}

omit [Ground k] in
@[elab_as_elim] theorem degree_induction {p : (Idx X →₀ ℕ) → Prop} (zero : p 0) (step : ∀ d j, p d → p (d + .single j 1)) (d) : p d := by
  refine Finsupp.induction₂ d zero fun j n d _ _ h => ?_
  exact Nat.rec (motive := fun n => p (d + .single j n)) (by simpa) (fun n i => by simpa [add_assoc] using step _ j i) n

theorem Onto.twist {E' E : X → Submodule k (κ → k)} {F : X → Submodule k (μ → k)} (b : Subbundle K)
    (h : Onto R (fun p => tensor (E' p) (K p)) (fun p => tensor (E p) (K p)) fun p => tensor (F p) (K p)) : Onto (R.twist (R K)) E' E F := by
  intro f a a' e z y m
  have := Fintype.ofFinite κ
  obtain ⟨x, hx, r⟩ := h (kroneckerOneRight ι f) (a.tensor b) (a'.tensor b) (fun p => by rw [QuotientVectorBundle.map_tensor, e])
    (fun p v => by simp [z, funext_iff]; constructor <;> simp +contextual) (fun i => y i.1 i.2) (by rwa [R.tensor_eq a' b])
  exact ⟨fun i a => x (i, a), by rwa [R.tensor_eq a b] at hx, by ext a b; rw [act_kroneckerOneRight] at r; simpa [act_eq] using congrFun r (a, b)⟩

theorem le_of_gives (g : (restrict R).Gives P) {E : X → Submodule k (κ → k)} (b : Subbundle E) : P E ≤ R E := fun x m => by
  have := Fintype.ofFinite κ
  obtain ⟨N, n, A, hA, r⟩ := b.exists_steady.exists
  obtain rfl := funext r
  obtain ⟨φ, hφ, rfl⟩ := Mod.mem_image'.1 ((g hA).le m)
  have h (j : Fin n) := hφ j b (hA.deg · j) fun p => ⟨Pi.single j 1, by ext; simp⟩
  convert Submodule.sum_mem _ (t := .univ) fun j _ => h j; simp

theorem ge_of_gives (g : (restrict R).Gives P) (s : (restrict R).Extends) (b : Subbundle K) {c m} (h : (restrict R).IsKernel c m (R K))
    (e : ∀ p v, v ∈ K p ↔ (c · p) ⬝ᵥ v = 0) (x : ((restrict R).sub (R K)).Exact) : R K ≤ P K := fun v hv => by
  obtain ⟨N, n, A, hA, r⟩ := b.exists_steady.exists
  obtain ⟨p⟩ := Variety.nonempty X
  obtain ⟨u, hu, z⟩ := x.onto isForm_bas (exists_bas_ne m) (d := 0) (v := fun i => .of ((LinearMap.proj p : (X → k) →ₗ[k] k).smulRight (v i)))
    (Mod.mem_sub_N_iff.2 ⟨fun i => mem_restrict_zero (by simpa using R.mem_base hv i), fun f _ => Submodule.smul_mem _ (f p) hv⟩)
  have e p : K p = (of fun (_ : Unit) i => c i p).mulVecLin.ker := by ext; simp [e, funext_iff, mulVec]
  have hB : Steady (fun p => of fun (_ : Unit) i => c i p) m := ⟨fun _ => h.form, fun p q => by
    have h p := (of fun (_ : Unit) i => c i p).mulVecLin.finrank_range_add_finrank_ker
    have := (h p).trans (h q).symm
    rwa [← e, ← e, b.rank_eq p q, add_left_inj] at this⟩
  rw [show v = ∑ l, (u l · (bas m l)) by ext i; simpa [sub_eq_zero] using mem_null_zero.1 (Mod.mem_sub_Z_iff.1 z i), ← funext r, g hA]
  refine sum_mem fun l _ => ?_
  have hu := Mod.mem_sub_N_iff.1 (hu l)
  obtain ⟨w, hw, z⟩ := s.exact hA hB (fun p => (r p).trans (e p)) (Mod.mem_pi_N_iff _ |>.2 hu.1) (by simpa [matrixAction_apply] using (h.iff 0 hu.1).2 hu.2)
  exact ⟨_, Mod.mulN _ (isForm_bas l) hw _, funext fun i => by
    simpa [sub_eq_zero, eq_comm (a := u l i _)] using (Mod.mem_pi_Z_iff _).1 z i _ ((isForm_bas l).cast (zero_add _).symm)⟩

def Embeds (g : (restrict R).Gives P) : Vect X → Prop := Vect.lift (fun A => P A.top ⊓ R A.bot ≤ P A.bot) fun A B f c => by
  have r x := R.mem_inter (x := x) f A.top_bundle B.bot_bundle A.bot_bundle c.bot
  have l := le_of_gives g A.top_bundle
  simp [SetLike.le_def, ← (c.point P).1, (c.point P).2, r] at l ⊢; grind

theorem ge_of_embeds (g : (restrict R).Gives P) {x y} {n : ℕ} (h : Embeds g x) {E : X → Submodule k (κ → k)} (b : Subbundle E)
    (e : Vect.Exact (QuotientVectorBundle.quot b).cls (n * x) y) : R E ≤ P E := by
  have step {x y z} (e : Vect.Exact x y z) : (Embeds g y → Embeds g x) ∧ (Embeds g x → Embeds g z → Embeds g y) := by
    obtain ⟨a, b, c, l, l'⟩ := e
    exact ⟨fun h v m => h ⟨P.mono b c l' m.1, m.2⟩, fun h h' v m => h ⟨h' ⟨m.1, R.mono a b l m.2⟩, m.2⟩⟩
  have all (n : ℕ) : Embeds g (n * x) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact inf_le_left (b := R _)
    | succ n i => simpa [add_mul] using (step (Vect.exact_add _ _)).2 i h
  refine fun v m => (step e).1 (all n) ⟨?_, m⟩
  classical
  have := Fintype.ofFinite κ
  obtain ⟨p⟩ := Variety.nonempty X
  simpa [-PrePoint.mem_top] using (g ⟨Deg.scalar (ι := κ) (g := 1) (.const 1), fun _ _ => rfl⟩).ge (x := v)
    ⟨fun i => .of ((LinearMap.proj p : (X → k) →ₗ[k] k).smulRight (v i)), (Mod.mem_pi_N_iff _).2 fun i => mem_restrict_zero (by simpa using R.mem_base m i),
      by rw [matrixAction_scalar]; simp⟩

variable (Γ) in
structure Count.Bound (c : Count G R) where
  L : Γ → Vect X
  z : (Idx X →₀ ℕ) →+ Γ
  L_zero : L 0 = 1
  L_add (a b) : L (a + b) = L a * L b
  of_forms {ι : Type} [Finite ι] {d} {u : X → ι → k} : (∀ i, IsForm d (u · i)) → (∀ p, u p ≠ 0) → Vect.of (fun p => k ∙ u p) = L (-z d)
  ample (x) : ∃ (n : ℕ) (m y : _), Vect.Exact x ((n : Vect X) * L (z m)) y
  p : Γ → G
  affine (a j) : p (a + z (.single j 1)) + p (a - z (.single j 1)) = 2 * p a
  base : c.χ (ι := Unit) (fun _ => ⊤) = -p 0
  le {A : QuotientVectorBundle X} {a} : A.cls = L a → c.χ A.bot - c.χ A.top ≤ p a

namespace Count.Bound
variable {c : Count G R} (B : c.Bound Γ)
omit [IsStrictOrderedRing G]

theorem of_full (d) : Vect.of (full d) = B.L (-B.z d) := B.of_forms isForm_bas fun p => Function.ne_iff.2 (exists_bas_ne d p)
theorem of_pencil (j) : Vect.of (fun p : X => pencil (proj p j)) = B.L (-B.z (.single j 1)) := B.of_forms (.pen j) (by simp)

theorem quot_pencil (j) : (QuotientVectorBundle.quot ((Morphism.proj j).pull .pencil)).cls = B.L (B.z (.single j 1)) := by
  have b := (Morphism.proj (X := X) j).pull .pencil
  have : Vect.of (fun p : X => pencil (proj p j)) * (QuotientVectorBundle.quot b).cls = 1 := Vect.mul_quot b b (.proj (1, 0) - .proj (0, 1)) (fun _ _ => mem_pencil) fun p => by
    by_contra! h
    exact pencil_ne_zero (proj p j) (by have := h ![0, 1]; have := h ![1, 0]; simp_all [mem_pencil, funext_iff, -pencil_ne_zero])
  exact (left_inv_eq_right_inv (by rw [B.of_pencil, ← B.L_add, add_neg_cancel, B.L_zero]) this).symm

theorem twist_le {A : QuotientVectorBundle X} {a} (h : A.cls = B.L a) (d) : c.ht (B.L (-B.z d) * .of A.bot) - c.ht (B.L (-B.z d) * .of A.top) ≤ B.p (a - B.z d) := by
  have f := subbundle_full d
  have := B.le (A := (QuotientVectorBundle.sub f).mul A) (a := a - B.z d) (by rw [← Vect.cls_mul, ← Vect.of_eq, B.of_full, h, ← B.L_add, neg_add_eq_sub])
  simpa only [QuotientVectorBundle.bot_tensor, bot_sup_eq, c.eq_ht (f.tensor A.bot_bundle), c.eq_ht (f.tensor A.top_bundle), Vect.of_tensor f A.bot_bundle,
    Vect.of_tensor f A.top_bundle, B.of_full] using this

theorem ht_mul (b : Subbundle K) (d) (n : ℕ) : c.ht (B.L (-B.z d) * (.of K * n)) = n * c.ht (B.L (-B.z d) * .of K) := by
  rw [← mul_assoc, mul_comm, ← B.of_full, ← Vect.of_tensor (subbundle_full d) b, c.ht_natCast_mul ((subbundle_full d).tensor b)]

theorem ht_natCast (d) (n : ℕ) : c.ht (B.L (-B.z d) * n) = n * c.ht (B.L (-B.z d)) := by simpa using B.ht_mul (ι := Unit) (.const ⊤) d n

theorem exact_sub (b : Subbundle K) {q : Γ → G} (h : ∀ d, c.ht (B.L (-B.z d) * .of K) = q (-B.z d))
    (a : ∀ a j, q (a + B.z (.single j 1)) + q (a - B.z (.single j 1)) = 2 * q a) : ((restrict R).sub (R K)).Exact := by
  have e {κ : Type} [Finite κ] {E : X → Submodule k (κ → k)} (b' : Subbundle E) (n : ℕ) (e) (r : Vect.of E = B.L (-B.z e) * n) (d) :
      c.χ (fun p => tensor (tensor (full d p) (E p)) (K p)) = n * q (-B.z (d + e)) := by
    rw [c.eq_ht (((subbundle_full d).tensor b').tensor b), Vect.of_tensor ((subbundle_full d).tensor b') b, Vect.of_tensor (subbundle_full d) b', r,
      ← h, ← B.ht_mul b, B.of_full, map_add, neg_add, B.L_add]; congr 1; ring
  have e₀ := e (κ := Unit) (.const ⊥) 0 0 (by simp)
  have e₁ := e (κ := Unit) (.const ⊤) 1 0 (by simp [B.L_zero])
  have e₂ := e (κ := Fin 2) (.const ⊤) 2 0 (by simp [B.L_zero])
  have e₃ j := e ((Morphism.proj j).pull .pencil) 1 (.single j 1) (by simp [B.of_pencil])
  have x : (restrict (R.twist (R K))).Exact := exact_of_onto (fun d j => .twist b (c.onto (by rw [e₀, e₁, e₃]; simp))) fun d j => .twist b (c.onto (by
    rw [e₁, e₂, e₃]; simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, ← a _ j, map_add, map_zero]; exact le_of_eq (by abel_nf)))
  refine fun j => Mod.square_of_quotients (.pen j 0) (.pen j 1) fun d => ⟨_, _, _, _, d, .mk' (fun φ => .of (.pi fun i => Dual.of.symm (φ i))) fun _ _ => rfl,
    x j, fun ψ => ⟨fun i => .of (.proj i ∘ₗ Dual.of.symm ψ), rfl⟩, fun _ => ⟨rfl, rfl⟩, fun n φ => ⟨?_, ?_⟩⟩
  · simp only [Mod.mem_sub_N_iff, forall_forms, mem_restrict, R.mem_twist]; rfl
  · rw [Mod.mem_sub_Z_iff]; exact ⟨fun h f hf => funext (h · f hf), fun h i f hf => congrFun (h f hf) i⟩

variable [IsStrictOrderedRing G]

theorem ht_neg (d) : c.ht (B.L (-B.z d)) = -B.p (-B.z d) := by
  refine le_antisymm ?_ ?_
  · have step d j (h : c.ht (B.L (-B.z d)) ≤ -B.p (-B.z d)) : c.ht (B.L (-B.z (d + .single j 1))) ≤ -B.p (-B.z (d + .single j 1)) := by
      have := B.twist_le (B.quot_pencil j) d
      have a := B.affine (-B.z d) j
      simp only [Vect.of_top, B.of_pencil, B.ht_natCast, ← B.L_add, map_add, neg_add, sub_eq_add_neg, add_comm (B.z _) (-_)] at this a ⊢
      norm_num at this; linarith
    exact degree_induction (by simp [B.L_zero, ← B.base, c.eq_ht]) step d
  · have := B.le (A := .sub (subbundle_full d)) ((Vect.of_eq _).symm.trans (B.of_full d))
    simp only [c.bot, c.eq_ht (subbundle_full d), B.of_full] at this; linarith

theorem exists_row (m) : ∃ (ι : Type) (_ : Fintype ι) (K : X → Submodule k (ι → k)) (b : Subbundle K) (r : ι → X → k), (∀ i, IsForm m (r i)) ∧
    (∀ p, ∃ i, r i p ≠ 0) ∧ (∀ p, K p ≤ (dotProductBilin k k (r · p)).ker) ∧ (QuotientVectorBundle.quot b).cls = B.L (B.z m) ∧
    ∀ d, B.p (B.z m - B.z d) ≤ c.ht (B.L (-B.z d) * .of K) + Nat.card ι * B.p (-B.z d) := by
  induction m using degree_induction with
  | zero =>
    exact ⟨Unit, inferInstance, _, .const ⊥, 1, fun _ => .const 1, by simp, by simp, by simp [B.L_zero, Vect.one_def], fun d => by
      simpa [c.bot] using (c.eq_ht (ι := Unit) (.const ⊥)).le⟩
  | step m j h =>
    obtain ⟨ι, _, K, b, r, f, n, l, q, h⟩ := h
    have b' := (Morphism.proj (X := X) j).pull .pencil
    have s := (QuotientVectorBundle.quot b).mul_bundle (.quot b')
    refine ⟨ι × Fin 2, inferInstance, _, s, fun i p => r i.1 p * pen (proj p j) i.2.rev * (-1) ^ i.2.1, fun _ => ((f _).mul (.pen ..)).mul_const _, fun p => ?_, fun p => ?_,
      by rw [map_add, B.L_add, ← q, ← B.quot_pencil, Vect.cls_mul]; exact QuotientVectorBundle.cls_eq_of_rename (.refl _) fun p => ⟨by ext; simp, rfl⟩, fun d => ?_⟩
    · obtain ⟨i, n⟩ := n p; obtain ⟨a, e⟩ := exists_pencil_eq_one (proj p j); exact ⟨(i, a.rev), by simpa [e]⟩
    · have e (v : ι → k) (w : Fin 2 → k) : (fun i : ι × Fin 2 => r i.1 p * pen (proj p j) i.2.rev * (-1) ^ i.2.1) ⬝ᵥ (fun i => v i.1 * w i.2) =
          (r · p) ⬝ᵥ v * (pen (proj p j) 1 * w 0 - pen (proj p j) 0 * w 1) := by
        simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul]; congr! 1; simp; ring
      exact sup_le (tensor_le.2 fun v m w _ => (e v w).trans (mul_eq_zero_of_left (l p m) _))
        (tensor_le.2 fun v _ w m => (e v w).trans (mul_eq_zero_of_right _ (mem_pencil.1 m)))
    · let A : QuotientVectorBundle X := ⟨s, b.tensor (.const ⊤), fun _ => le_sup_left⟩
      have e : A.cls = B.L (B.z m - B.z (.single j 1)) := by
        rw [sub_eq_add_neg, B.L_add, ← q, ← B.of_pencil, Vect.of_eq b', Vect.cls_mul]
        obtain ⟨p⟩ := Variety.nonempty X
        have i (S : Submodule k (ι × Fin 2 → k)) : S.map (actₗ k (scalarMatrixOf k fun x => x)) = S := by ext; simp
        have t p : tensor ⊤ (pencil (proj p j)) ⊓ tensor (K p) ⊤ = tensor (K p) (pencil (proj p j)) ⊔ tensor ⊤ ⊥ := by
          rw [QuotientVectorBundle.tensor_bot]; ext; simp [and_comm]
        refine (QuotientVectorBundle.cls_eq_of_onto (A := (QuotientVectorBundle.quot b).mul (.sub b')) (B := A) (scalarMatrixOf k fun x => x) (fun p => (congrArg (· ⊔ _) (i _)).trans (sup_comm ..))
          (fun p => (i _).le.trans ((t p).ge.trans inf_le_right)) ?_).symm
        have := Submodule.finrank_sup_add_finrank_inf_eq (tensor ⊤ (pencil (proj p j))) (tensor (K p) ⊤)
        rw [t, sup_comm] at this
        have h₁ := A.finrank_eq p; have h₂ := ((QuotientVectorBundle.quot b).mul (.sub b')).finrank_eq p
        dsimp only [A] at *; omega
      have t := B.twist_le e d
      have a := B.affine (B.z m - B.z d) j
      simp only [A, Vect.of_tensor b (.const ⊤), Vect.of_top, B.ht_mul b] at t
      simp only [map_add, Nat.card_prod, Nat.cast_mul, Nat.card_fin, Nat.cast_ofNat] at t ⊢
      rw [sub_right_comm] at t; rw [add_sub_right_comm]; linarith [h d]

include B in
theorem exists_point : ∃ P : VPoint X V, P.toPrePoint = R := by
  have h m : ∃ (ι : Type) (_ : Fintype ι) (K : X → Submodule k (ι → k)) (b : Subbundle K) (r : _), (restrict R).IsKernel r m (R K) ∧
      (∀ p v, v ∈ K p ↔ (r · p) ⬝ᵥ v = 0) ∧ (QuotientVectorBundle.quot b).cls = B.L (B.z m) ∧ ((restrict R).sub (R K)).Exact := by
    classical
    obtain ⟨ι, _, K, b, r, f, n, l, q, h⟩ := B.exists_row m
    have e p v : v ∈ K p ↔ (r · p) ⬝ᵥ v = 0 := by
      have o : Vect.rank (B.L (B.z m)) = 1 := Nat.eq_one_of_mul_eq_one_right (n := Vect.rank (B.L (-B.z m))) (by simp [← map_mul, ← B.L_add, B.L_zero])
      have a := Vect.rank_cls (.quot b) p
      obtain ⟨i, n⟩ := n p
      have := Submodule.finrank_lt (s := (dotProductBilin k k (r · p)).ker) fun e => n (by simpa using e.ge (x := Pi.single i 1) trivial)
      rw [q, o] at a; dsimp only at a; rw [finrank_top] at a
      exact SetLike.ext_iff.1 (Submodule.eq_of_le_of_finrank_le (l p) (by omega)) v
    refine ⟨ι, _, K, b, r, ⟨f, n, fun d φ m => ?_⟩, e, q, B.exact_sub b (q := fun a => B.p (B.z m + a) - Nat.card ι * B.p a) (fun d => ?_) fun a j => ?_⟩
    · rw [← matrixAction_mem_null_iff (A := fun p => of fun (_ : Unit) i => r i p) (fun _ => f) b (by simp [e, funext_iff, mulVec]) m]; simp [matrixAction_apply]; rfl
    · have t := B.twist_le q d
      simp only [Vect.of_top, B.ht_natCast, B.ht_neg, ← sub_eq_add_neg] at t ⊢; linarith [h d]
    · simp only [← add_assoc, ← add_sub_assoc]; linear_combination B.affine (B.z m + a) j - Nat.card ι * B.affine a j
  have t := B.exact_sub (ι := Unit) (.const ⊤) (q := (-B.p ·)) (by simp [B.ht_neg]) fun a j => by linear_combination -B.affine a j
  have x : (restrict R).Exact := fun j => Mod.square_of_quotients (.pen j 0) (.pen j 1) fun d =>
    ⟨_, _, _, _, d, Pi.constAddMonoidHom .., t j, fun φ => ⟨φ (), rfl⟩, fun _ => ⟨rfl, rfl⟩, by simpa using fun _ _ m _ => apply_mem_base m⟩
  have s : (restrict R).Extends := .of_forall fun m => let ⟨_, _, _, _, _, i, _, _, x'⟩ := h m; ⟨_, _, _, _, _, i.shift x x'⟩
  obtain ⟨P, g⟩ := Mod.exists_point x s rfl
  refine ⟨P, PrePoint.ext fun κ _ E b => (le_of_gives g b).antisymm ?_⟩
  obtain ⟨n, m, y, e⟩ := B.ample (QuotientVectorBundle.quot b).cls
  obtain ⟨ι, _, K, b', r, i, z, q, x'⟩ := h m
  exact ge_of_embeds g (x := (QuotientVectorBundle.quot b').cls) (fun _ m => ge_of_gives g s b' i z x' m.2) b (q ▸ e)

end Count.Bound
end GaussianFoundations.Points.Pencils
