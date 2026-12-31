import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Lattices

noncomputable section

namespace SteinbergRankThree.Bundles.Tests.Lattices

open GaussianFoundations Maass RankTwoForms Curves CategoryTheory Function

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M : Weights} {V : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V] {e : ℕ} {𝒯 : Tests K}
  {I : Finset (Curve 𝒯.B)} {S : Set Site} {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {ρ : State M (UnitBallSubring₆ K) e} (L : 𝒯.Lattices I S φ ρ) {a b : Bop K} {m n : ℕ}

variable (K) in
abbrev pow (n : ℕ) : Bop K := (Bop.power K 1).1 ^ n

theorem on_pow (n) : (pow K n).On S := (Bop.on_power S 1).pow n

theorem pow_comm (n) (a : Bop K) : Commute (pow K n) a := (on_pow n).central a

theorem κ_pow (n) : L.κ (pow K n) = L.κ (Bop.power K 1) ^ n := by
  induction n with
  | zero => simp [pow, L.κ_one]
  | succ n h => rw [pow, pow_succ, L.κ_mul (on_pow n) (by simp), h, pow_succ]

theorem κ_apply (x : a.On S) (y : b.On S) (v) : L.κ a (L.κ b v) = L.κ (a * b) v := by rw [L.κ_mul x y]; rfl

theorem injective (n) : Injective (L.κ (pow K n)) := by
  obtain ⟨b, h⟩ := ((Bop.power K 1).isUnit.pow n).exists_right_inv
  exact LeftInverse.injective (g := L.κ b) fun v => by rw [L.κ_apply ((on_pow n).of_mul_eq_one h) (on_pow n), ← pow_comm, h, L.κ_one]; rfl

structure Obj where
  P : K.Sub Unit
  A : Pieces φ
  of : L.Of P A

namespace Obj

variable {L} (X Y Z : L.Obj)

def Maps (a : Bop K) : Prop := a.On S ∧ ∀ d, ∀ x ∈ X.A.obj d, L.κ a x ∈ Y.A.obj d

variable {X Y Z} in
theorem Maps.mul (h : Y.Maps Z a) (k : X.Maps Y b) : X.Maps Z (a * b) := ⟨h.1.mul k.1, fun d x m => L.κ_apply h.1 k.1 x ▸ h.2 d _ (k.2 d x m)⟩

variable {X Y} in
theorem maps_one (l : X.A.obj ≤ Y.A.obj) : X.Maps Y 1 := ⟨by simp, by rw [L.κ_one]; exact l⟩

theorem maps_pow (n) : X.Maps X (pow K n) := by
  induction n with
  | zero => rw [pow, pow_zero]; exact maps_one le_rfl
  | succ n h => rw [pow, pow_succ]; exact h.mul ⟨by simp, fun d x m => L.stable d X.of ⟨x, m, rfl⟩⟩

structure Layer (n : ℕ) where
  Q : NefGradedModule M (UnitBallSubring₆ K)
  good : Q.Good
  size : ρ.size Q = n * 𝒯.ν I X.P
  π (d) : X.A.obj d →ₗ[UnitBallSubring₆ K] Q.obj d
  onto (d) : Surjective (π d)
  ker (d x) : π d x = 0 ↔ ∃ y ∈ X.A.obj d, L.κ (pow K n) y = x
  act {a b : M.nef} {s} (m : s ∈ M.sec (b - a)) (x) : Q.act a b s (π a x) = π b ⟨φ s x, X.A.act_mem m x.2⟩

@[irreducible] def layer (n) : X.Layer n := Nonempty.some <| by
  obtain ⟨Q, ⟨π, s, k, a⟩, g, e⟩ := L.size (B := X.A.map (f := L.κ (pow K n)) fun _ x _ s => congr($(L.commute s (on_pow n)) x)) n X.of fun _ => by rw [← κ_pow]
  exact ⟨Q, g, e, π, s, k, a⟩

variable {X Y Z}

theorem Maps.exists_hom (h : X.Maps Y a) (k : X.Maps Y b) (q : pow K n * b = a * pow K m) :
    ∃ u : (X.layer m).Q ⟶ (Y.layer n).Q, ∀ d x, u.app d ((X.layer m).π d x) = (Y.layer n).π d ⟨_, h.2 d x x.2⟩ := by
  have (d : M.nef) : ∃ u : (X.layer m).Q.obj d →ₗ[UnitBallSubring₆ K] (Y.layer n).Q.obj d, ∀ x, u ((X.layer m).π d x) = (Y.layer n).π d ⟨_, h.2 d x x.2⟩ := by
    refine ⟨Submodule.liftQ _ ((Y.layer n).π d ∘ₗ (L.κ a).restrict (h.2 d)) (fun x z => ?_) ∘ₗ
      (LinearMap.quotKerEquivOfSurjective _ ((X.layer m).onto d)).symm.1, fun _ => by simp; rfl⟩
    obtain ⟨y, r, s⟩ := ((X.layer m).ker d x).1 z
    exact ((Y.layer n).ker d _).2 ⟨_, k.2 d y r, by rw [L.κ_apply (on_pow n) k.1, q, ← L.κ_apply h.1 (on_pow m), s]; rfl⟩
  choose u e using this
  refine ⟨⟨u, fun s => ((X.layer m).onto _).forall.2 fun x => ?_⟩, e⟩
  rw [Layer.act _ s, e, e, Layer.act _ s]; exact congrArg _ (Subtype.ext congr($(L.commute _ h.1) x.1))

def Maps.hom (h : X.Maps Y a) (n) : (X.layer n).Q ⟶ (Y.layer n).Q := (h.exists_hom h (pow_comm n a)).choose

theorem Maps.hom_apply (h : X.Maps Y a) (d x) : (h.hom n).app d ((X.layer n).π d x) = (Y.layer n).π d ⟨_, h.2 d x x.2⟩ :=
  (h.exists_hom h (pow_comm n a)).choose_spec d x

theorem hom_ext {Q} {u v : (X.layer n).Q ⟶ Q} (h : ∀ d x, u.app d ((X.layer n).π d x) = v.app d ((X.layer n).π d x)) : u = v :=
  NefGradedModule.hom_ext fun d => ((X.layer n).onto d).forall.2 (h d)

theorem Maps.hom_mul (h : Y.Maps Z a) (k : X.Maps Y b) : (h.mul k).hom n = k.hom n ≫ h.hom n :=
  hom_ext fun _ _ => by simp [hom_apply, L.κ_apply h.1 k.1]

theorem hom_one (h : X.Maps Y 1) (d x) : (h.hom n).app d ((X.layer n).π d x) = (Y.layer n).π d ⟨x, by simpa [L.κ_one] using h.2 d x x.2⟩ := by
  simp [h.hom_apply, L.κ_one]

theorem rk_pow : ρ.rk ((X.maps_pow m).hom (n + m)) = n * 𝒯.ν I X.P := by
  have (m n k : ℕ) (s : n + m = k) : ∃ (u : (X.layer n).Q ⟶ (X.layer k).Q) (v : (X.layer k).Q ⟶ (X.layer m).Q),
      (∀ d x, u.app d ((X.layer n).π d x) = (X.layer k).π d ⟨_, (X.maps_pow m).2 d x x.2⟩) ∧ (∀ d x, v.app d ((X.layer k).π d x) = (X.layer m).π d x) ∧
        ρ.rk u = ρ.size (X.layer n).Q ∧ ρ.rk v = ρ.size (X.layer m).Q := by
    have q : pow K k = pow K m * pow K n := by rw [← pow_add, add_comm, s]
    obtain ⟨u, i⟩ := (X.maps_pow m).exists_hom (m := n) (n := k) (maps_one le_rfl) (by rw [q, mul_one])
    obtain ⟨v, p⟩ := (maps_one le_rfl).exists_hom (m := k) (n := m) (X.maps_pow n) (by rw [q, one_mul])
    simp only [L.κ_one, Module.End.one_apply] at p
    refine ⟨u, v, i, p, (ρ.shortExact (X.layer n).good (X.layer k).good (X.layer m).good (fun d => ?_) (fun d => ?_) fun d => ?_).imp_right And.left⟩
    · simp only [injective_iff_map_eq_zero, ((X.layer n).onto d).forall, i, Layer.ker, q, ← L.κ_apply (on_pow m) (on_pow n), (L.injective m).eq_iff]
      exact fun _ => id
    · refine ((X.layer k).onto d).forall.2 fun x => ⟨fun z => ?_, fun ⟨y, z⟩ => ?_⟩
      · obtain ⟨y, r, s⟩ := ((X.layer m).ker d x).1 (p d x ▸ z); exact ⟨_, (i d ⟨y, r⟩).trans (congrArg _ (Subtype.ext s))⟩
      · obtain ⟨y, rfl⟩ := (X.layer n).onto d y; rw [← z, i, p, Layer.ker]; exact ⟨y, y.2, rfl⟩
    · exact ((X.layer m).onto d).forall.2 fun x => ⟨_, p d x⟩
  obtain ⟨u, -, i, -, x, -⟩ := this m n _ rfl
  obtain ⟨-, v, -, p, -, y⟩ := this n m _ (add_comm ..)
  rw [show (X.maps_pow m).hom (n + m) = v ≫ u from hom_ext fun _ _ => by simp [Maps.hom_apply, i, p], ← (X.layer n).size]
  linarith [ρ.nullity (Layer.good _) (Layer.good _) (Layer.good _) v u, ρ.comp_le_left (Layer.good _) (Layer.good _) (Layer.good _) v u]

theorem rk_saturated (h : X.Maps Y 1) (s : ∀ d, ∀ x ∈ Y.A.obj d, L.κ (pow K n) x ∈ X.A.obj d → x ∈ X.A.obj d) : ρ.rk (h.hom n) = n * 𝒯.ν I X.P := by
  have i (d) : Injective ((h.hom n).app d) := by
    simp only [injective_iff_map_eq_zero, ((X.layer n).onto d).forall, hom_one, Layer.ker]
    exact fun x ⟨y, m, e⟩ => ⟨y, s d y m (e ▸ x.2), e⟩
  have g := (X.layer n).good; have k := (Y.layer n).good
  exact (ρ.shortExact g k (k.of_surjective (h.hom n).range.mkQ (fun _ => Submodule.mkQ_surjective _)
    (g.regular.coker k.regular _ fun d => by rw [LinearMap.ker_eq_bot.2 (i d), len_bot])) (v := (h.hom n).range.mkQ) i
      (fun _ => LinearMap.exact_map_mkQ_range _) fun _ => Submodule.mkQ_surjective _).1.trans (X.layer n).size

theorem rk_sup {W : L.Obj} (i : W.A.obj = X.A.obj ⊓ Y.A.obj) (s : Z.A.obj = X.A.obj ⊔ Y.A.obj) (x : X.Maps Z 1) (y : Y.Maps Z 1) (n : ℕ) :
    ρ.rk (NefGradedModule.fst .. ≫ x.hom n + NefGradedModule.snd .. ≫ y.hom n) = n * 𝒯.ν I Z.P ∧ n * 𝒯.ν I X.P + n * 𝒯.ν I Y.P = n * 𝒯.ν I W.P + n * 𝒯.ν I Z.P := by
  have g := (X.layer n).good.prod (Y.layer n).good
  simp only [← (layer _ n).size]
  rw [← ρ.size_sum (X.layer n).good (Y.layer n).good (NefGradedModule.isSum ..) g]
  replace s (d v) : v ∈ Z.A.obj d ↔ ∃ a ∈ X.A.obj d, ∃ b ∈ Y.A.obj d, a + b = v := s ▸ Submodule.mem_sup
  have j (d v) : v ∈ W.A.obj d ↔ v ∈ X.A.obj d ∧ v ∈ Y.A.obj d := i ▸ .rfl
  refine (ρ.shortExact (W.layer n).good g (Z.layer n).good (u := (maps_one (i.trans_le inf_le_left)).hom n ≫ NefGradedModule.inl .. -
    (maps_one (i.trans_le inf_le_right)).hom n ≫ NefGradedModule.inr ..) (fun d => ?_) (fun d => .of_comp_of_mem_range ?_ ?_) fun d => ?_).2
  · refine (injective_iff_map_eq_zero _).2 (((W.layer n).onto d).forall.2 fun w z => ?_)
    simp [hom_one, Layer.ker] at z ⊢
    obtain ⟨⟨a, p, q⟩, b, r, t⟩ := z
    exact ⟨a, (j d a).2 ⟨p, L.injective n (t.trans q.symm) ▸ r⟩, q⟩
  · exact funext (((W.layer n).onto d).forall.2 fun w => by simp [hom_one])
  · refine Prod.forall.2 (((X.layer n).onto d).forall.2 fun p => ((Y.layer n).onto d).forall.2 fun q z => ?_)
    simp [hom_one] at z
    rw [← map_add, Layer.ker] at z
    obtain ⟨_, m, z⟩ := z
    obtain ⟨a, r, b, t, rfl⟩ := (s d _).1 m
    have k : p - L.κ (pow K n) a = L.κ (pow K n) b - q := by rw [sub_eq_sub_iff_add_eq_add, add_comm (L.κ _ b), ← map_add, z]; rfl
    refine ⟨(W.layer n).π d ⟨_, (j d _).2 ⟨sub_mem p.2 ((X.maps_pow n).2 d a r), k ▸ sub_mem ((Y.maps_pow n).2 d b t) q.2⟩⟩, Prod.ext ?_ ?_⟩ <;>
      simp [hom_one]
    · rw [eq_comm, ← sub_eq_zero, ← map_sub, Layer.ker]; exact ⟨a, r, by simp⟩
    · rw [neg_eq_iff_add_eq_zero, ← map_add, Layer.ker]; exact ⟨b, t, by simp [k]⟩
  · refine ((Z.layer n).onto d).forall.2 fun z => ?_
    obtain ⟨a, r, b, t, k⟩ := (s d _).1 z.2
    exact ⟨((X.layer n).π d ⟨a, r⟩, (Y.layer n).π d ⟨b, t⟩), by simp [hom_one]; rw [← map_add]; exact congrArg _ (Subtype.ext k)⟩

end Obj

end SteinbergRankThree.Bundles.Tests.Lattices
