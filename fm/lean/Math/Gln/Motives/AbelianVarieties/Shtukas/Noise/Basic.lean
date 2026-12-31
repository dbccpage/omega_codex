import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicSize

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory
open Filter Function

namespace HasDim
variable {E : Type*} [AddCommGroup E] [HasDim E] {A B C : AddSubgroup E}

attribute [simp] dim_bot def_bot

def excess (A B : AddSubgroup E) : ℝ := dim (A ⊔ B) - dim B

namespace Def

theorem sup (a : Def A) (b : Def B) : Def (A ⊔ B) := def_sup a b
theorem inf (a : Def A) (b : Def B) : Def (A ⊓ B) := def_inf a b

theorem dim_mono (a : Def A) (b : Def B) (le : A ≤ B) : dim A ≤ dim B :=
  le.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (dim_lt a b h).le

theorem dim_nonneg (a : Def A) : 0 ≤ dim A := dim_bot (E := E) ▸ def_bot.dim_mono a bot_le

theorem eq_of_dim_le (a : Def A) (b : Def B) (le : A ≤ B) (h : dim B ≤ dim A) : A = B :=
  le.eq_or_lt.resolve_right fun l => (dim_lt a b l).not_ge h

theorem eq_bot (a : Def A) (h : dim A ≤ 0) : A = ⊥ := (def_bot.eq_of_dim_le a bot_le (by simpa)).symm

theorem dim_sup_le (a : Def A) (b : Def B) : dim (A ⊔ B) ≤ dim A + dim B := by
  linarith [modular a b, (a.inf b).dim_nonneg]

theorem excess_eq (a : Def A) (b : Def B) : excess A B = dim A - dim (A ⊓ B) := by
  unfold excess; linarith [modular a b]

theorem excess_nonneg (a : Def A) (b : Def B) : 0 ≤ excess A B := sub_nonneg.2 (b.dim_mono (a.sup b) le_sup_right)

theorem le_iff (a : Def A) (b : Def B) : A ≤ B ↔ excess A B ≤ 0 :=
  ⟨fun h => by simp [excess, h], fun h => le_sup_left.trans (b.eq_of_dim_le (a.sup b) le_sup_right (sub_nonpos.1 h)).ge⟩

theorem excess_triangle (a : Def A) (b : Def B) (c : Def C) : excess A C ≤ excess A B + excess B C := by
  have h := modular (a.sup b) (b.sup c)
  have := b.dim_mono ((a.sup b).inf (b.sup c)) (le_inf le_sup_right le_sup_left)
  have := (a.sup c).dim_mono ((a.sup b).sup (b.sup c)) (sup_le_sup le_sup_left le_sup_right)
  unfold excess; linarith

theorem finsetSup {ι : Type*} {s : Finset ι} {A : ι → AddSubgroup E} (h : ∀ k ∈ s, Def (A k)) : Def (s.sup A) :=
  Finset.sup_induction def_bot (fun _ a _ b => a.sup b) h

theorem dim_finsetSup_le {ι : Type*} {s : Finset ι} {A : ι → AddSubgroup E} (h : ∀ k ∈ s, Def (A k)) :
    dim (s.sup A) ≤ ∑ k ∈ s, dim (A k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sum_cons]
    linarith [ih h.2, h.1.dim_sup_le (finsetSup h.2)]

end Def
end HasDim

variable {I : Index} {S : I → System} {φ : Fibre I S}
  {R M M' M'' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] {n n' t : I → ℕ} {ν τ a b : ℝ} {m m' : I → ℤ}

namespace Index

theorem HasSize.modulus (h : I.PowSize R n ν) : I.Modulus n := .of_moderate (Adic.one_lt_real R) h.moderate

theorem HasSize.pow_nonneg (h : I.PowSize R n ν) : 0 ≤ ν :=
  HasSize.one.le h (.of_forall fun _ => one_le_pow₀ (Adic.one_lt_real R).le)

theorem HasSize.pow_le (h : I.PowSize R t τ) (k : I.PowSize R n ν) (le : t ≤ n) : τ ≤ ν :=
  h.le k (.of_forall fun i => pow_le_pow_right₀ (Adic.one_lt_real R).le (le i))

theorem HasSize.pow_add (h : I.PowSize R t τ) (k : I.PowSize R n ν) : I.PowSize R (fun i => t i + n i) (τ + ν) :=
  (h.mul k).cast (fun _ => (_root_.pow_add ..).symm) rfl

theorem HasSize.pow_min (h : I.PowSize R t τ) (k : I.PowSize R n ν) :
    I.PowSize R (fun i => Min.min (t i) (n i)) (Min.min τ ν) := by
  refine ⟨.of_forall fun _ => pow_pos (Adic.pos_real R) _, (h.tendsto.min k.tendsto).congr fun i => ?_⟩
  simp only [Real.log_pow, Nat.cast_min]
  rw [min_div_div_right (I.U_nonneg i), min_mul_of_nonneg _ _ (Real.log_nonneg (Adic.one_lt_real R).le)]

theorem HasSize.pow_sub (k : I.PowSize R n ν) (h : I.PowSize R t τ) :
    I.PowSize R (fun i => n i - t i) (Max.max (ν - τ) 0) := by
  refine (k.div (h.pow_min k)).cast (fun i => ?_) (by grind)
  rw [div_eq_iff (pow_pos (Adic.pos_real R) _).ne', ← _root_.pow_add]; congr 1; dsimp only; omega

theorem HasSize.intSize_pow (h : I.PowSize R n ν) : I.IntSize (fun i => (Adic.L R : ℤ) ^ n i) ν :=
  h.cast (fun i => by simp) rfl

variable (I R) in
theorem exists_powSize (h : 0 ≤ ν) : ∃ n, I.PowSize R n ν := ⟨_, hasSize_digits (Adic.one_lt_real R) h⟩

variable (R) in
theorem Modulus.exists_powSize (h : I.Modulus n) : ∃ ν, I.PowSize R n ν :=
  (h.exists_hasSize (Adic.one_lt_real R).le).imp fun _ => And.right

theorem HasSize.exists_pow_le (h : I.PowSize R n ν) (h0 : 0 ≤ τ) (le : τ ≤ ν) : ∃ t ≤ n, I.PowSize R t τ :=
  let ⟨_, k⟩ := I.exists_powSize R h0
  ⟨_, fun _ => min_le_right .., min_eq_left le ▸ k.pow_min h⟩

theorem HasSize.int_ne (h : I.IntSize m a) : ∀ᶠ i in I.𝒰, m i ≠ 0 := h.pos.mono fun _ h => by simpa using h

theorem HasSize.int_nonneg (h : I.IntSize m a) : 0 ≤ a :=
  HasSize.one.le h (h.int_ne.mono fun _ h => by exact_mod_cast Int.one_le_abs h)

theorem HasSize.int_sizeLE (h : I.IntSize m a) : I.SizeLE (fun i => m i) a := h.sizeLE.of_le (.of_forall fun _ => le_rfl)

theorem HasSize.int_mul (h : I.IntSize m a) (k : I.IntSize m' b) : I.IntSize (fun i => m i * m' i) (a + b) :=
  (h.mul k).cast (fun i => by simp) rfl

theorem intSize_const {k : ℤ} (h : k ≠ 0) : I.IntSize (fun _ => k) 0 := HasSize.const (by simpa)

theorem SizeLE.exists_intSize (h : I.SizeLE (fun i => m i) a) (ne : ∀ᶠ i in I.𝒰, m i ≠ 0) : ∃ b ≤ a, I.IntSize m b :=
  let ⟨b, _, k⟩ := h.moderate.exists_hasSize_int ne
  ⟨b, k.sizeLE_iff.1 h.abs, k⟩

theorem Negligible.intSize (h : I.Negligible fun i => m i) (ne : ∀ᶠ i in I.𝒰, m i ≠ 0) : I.IntSize m 0 :=
  let ⟨_, le, k⟩ := h.exists_intSize ne
  le.antisymm k.int_nonneg ▸ k

namespace Null
variable {x y : I → M}

theorem zero : I.Null R fun _ => (0 : M) := fun _ _ => .of_forall fun _ => zero_mem _

theorem congr (h : I.Null R x) (e : ∀ᶠ i in I.𝒰, x i = y i) : I.Null R y :=
  fun n hn => (h n hn).mp (e.mono fun _ e h => e ▸ h)

theorem of_eq (h : I.Null R x) (e : ∀ i, x i = y i) : I.Null R y := h.congr (.of_forall e)

theorem add (h : I.Null R x) (k : I.Null R y) : I.Null R fun i => x i + y i :=
  fun n hn => ((h n hn).and (k n hn)).mono fun _ h => add_mem h.1 h.2

theorem map (h : I.Null R x) (f : I → M →ₗ[R] M') : I.Null R fun i => f i (x i) :=
  fun n hn => (h n hn).mono fun _ => map_mem_mults _

theorem neg (h : I.Null R x) : I.Null R fun i => -x i := h.map fun _ => -.id

theorem sub (h : I.Null R x) (k : I.Null R y) : I.Null R fun i => x i - y i :=
  (h.add k.neg).of_eq fun _ => (sub_eq_add_neg ..).symm

theorem smul (h : I.Null R x) (c : I → R) : I.Null R fun i => c i • x i := h.map fun i => c i • .id

theorem zsmul (h : I.Null R x) (m : I → ℤ) : I.Null R fun i => m i • x i := h.map fun i => m i • .id

theorem sum {ι : Type*} {s : Finset ι} {x : ι → I → M} (h : ∀ k ∈ s, I.Null R (x k)) : I.Null R fun i => ∑ k ∈ s, x k i :=
  fun n hn => ((eventually_all_finset s).2 fun k hk => h k hk n hn).mono fun _ => sum_mem

theorem apply {f : I → M →ₗ[R] M'} (h : I.Null R f) (x : I → M) : I.Null R fun i => f i (x i) :=
  h.map fun i => LinearMap.applyₗ (x i)

theorem comp_left {f : I → M →ₗ[R] M'} (h : I.Null R f) (g : I → M' →ₗ[R] M'') : I.Null R fun i => g i ∘ₗ f i :=
  h.map fun i => LinearMap.llcomp R M M' M'' (g i)

theorem comp_right {g : I → M' →ₗ[R] M''} (h : I.Null R g) (f : I → M →ₗ[R] M') : I.Null R fun i => g i ∘ₗ f i :=
  h.map fun i => LinearMap.lcomp R M'' (f i)

theorem res_map {f : I → M →ₗ[R] M'} (h : I.Null R f) (hn : I.Modulus n) : ∀ᶠ i in I.𝒰, Res.map (n i) (f i) = 0 :=
  (h n hn).mono fun _ h => Res.map_eq_zero.2 fun x => map_mem_mults (LinearMap.applyₗ x) h

end Null
end Index

theorem mem_mults_linearMap [Module.Free R M] {f : M →ₗ[R] M'} {n : ℕ} :
    f ∈ mults R _ n ↔ ∀ x, f x ∈ mults R M' n := by
  refine ⟨fun h x => map_mem_mults (LinearMap.applyₗ x) h, fun h => ?_⟩
  let b := Module.Free.chooseBasis R M
  choose y hy using fun k => (mem_mults R M').1 (h (b k))
  exact (mem_mults R _).2 ⟨b.constr R y, b.ext fun k => by simp [hy]⟩

theorem Adic.intCast_dvd_pow {m : ℤ} (h : m ≠ 0) : (m : R) ∣ (Adic.L R : R) ^ Nat.log 2 m.natAbs := by
  suffices ∀ k : ℕ, k ≠ 0 → (k : R) ∣ (Adic.L R : R) ^ Nat.log 2 k from
    .trans (by simpa only [map_natCast, eq_intCast] using map_dvd (Int.castRingHom R) (Int.dvd_natAbs_self (a := m)))
      (this _ (Int.natAbs_ne_zero.2 h))
  intro k
  induction k using Nat.strong_induction_on with | _ k ih
  intro hk
  by_cases c : k.Coprime (Adic.L R)
  · exact (Adic.isUnit_natCast.2 c).dvd
  obtain ⟨p, hp, ⟨j, rfl⟩, d⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
  have hj := right_ne_zero_of_mul hk
  have two := hp.two_le
  refine .trans ?_ (pow_dvd_pow _ ((Nat.log_mul_base one_lt_two hj).ge.trans (Nat.log_mono_right (by nlinarith))))
  rw [pow_succ', Nat.cast_mul]
  exact mul_dvd_mul (Nat.cast_dvd_cast d) (ih j (by nlinarith [Nat.pos_of_ne_zero hj]) hj)

variable (R) in
theorem Index.HasSize.exists_dvd_pow (h : I.IntSize m a) :
    ∃ e ν, I.PowSize R e ν ∧ ν ≤ Adic.L R * a ∧ ∀ᶠ i in I.𝒰, (m i : R) ∣ (Adic.L R : R) ^ e i := by
  have s : I.SizeLE (fun i => (Adic.L R : ℝ) ^ Nat.log 2 (m i).natAbs) (Adic.L R * a) :=
    (h.sizeLE.pow _).of_le <| h.int_ne.mono fun i ne => by
      have : Adic.L R ^ Nat.log 2 (m i).natAbs ≤ (m i).natAbs ^ Adic.L R :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
          (pow_right_comm 2 .. ▸ Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.2 ne)) _)
      simpa using (Nat.cast_le (α := ℝ)).2 this
  obtain ⟨ν, k⟩ := (Index.Modulus.of_moderate (Adic.one_lt_real R) s.moderate).exists_powSize R
  exact ⟨_, ν, k, k.sizeLE_iff.1 s, h.int_ne.mono fun _ => Adic.intCast_dvd_pow⟩

theorem Index.Null.of_zsmul [Module.Free R M] {x : I → M} (h : I.Null R fun i => m i • x i) (hm : I.IntSize m a) :
    I.Null R x := fun n hn => by
  obtain ⟨e, _, he, -, d⟩ := hm.exists_dvd_pow R
  filter_upwards [h _ (hn.add he.modulus), d] with i h ⟨c, hc⟩
  have := Submodule.smul_mem _ c h
  rwa [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm, ← hc, pow_smul_mem_mults, Nat.add_sub_cancel] at this

theorem Index.Null.of_apply [Module.Free R M] {f : I → M →ₗ[R] M'} (h : ∀ x : I → M, I.Null R fun i => f i (x i)) :
    I.Null R f := fun n hn => (I.uniform (P := fun i x => f i x ∈ mults R M' (n i)) fun x => h x n hn).mono
  fun _ => mem_mults_linearMap.2

namespace Fibre
variable [NoisesExist]

section
variable {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)]
  {f f' : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i} {Y Z : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
  {A : AddSubgroup (φ.E X)} {x : φ.E X}

@[simp] theorem hom_id (x : φ.E X) : φ.hom (fun _ => .id _) x = x := φ.noises.hom_id x

theorem hom_hom (g : ∀ i, X' i →+ X'' i) (f : ∀ i, X i →+ X' i) (x : φ.E X) :
    φ.hom g (φ.hom f x) = φ.hom (fun i => (g i).comp (f i)) x := φ.noises.hom_hom g f x

theorem hom_add (f f' : ∀ i, X i →+ X' i) (x : φ.E X) : φ.hom (fun i => f i + f' i) x = φ.hom f x + φ.hom f' x :=
  φ.noises.hom_add f f' x

theorem hom_congr (h : ∀ᶠ i in I.𝒰, f i = f' i) : φ.hom f = φ.hom f' := φ.noises.hom_congr h

theorem hom_ext (h : ∀ i x, f i x = f' i x) (x : φ.E X) : φ.hom f x = φ.hom f' x := by
  rw [hom_congr (.of_forall fun i => AddMonoidHom.ext (h i))]

def homAt (x : φ.E X) : (∀ i, X i →+ X' i) →+ φ.E X' := .mk' (φ.hom · x) fun f g => hom_add f g x

@[simp] theorem hom_zero (x : φ.E X) : φ.hom (fun i => (0 : X i →+ X' i)) x = 0 := (homAt x).map_zero

theorem hom_neg (f : ∀ i, X i →+ X' i) (x : φ.E X) : φ.hom (fun i => -f i) x = -φ.hom f x := (homAt x).map_neg f

theorem hom_sub (f f' : ∀ i, X i →+ X' i) (x : φ.E X) : φ.hom (fun i => f i - f' i) x = φ.hom f x - φ.hom f' x :=
  (homAt x).map_sub f f'

theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ i, X i →+ X' i) (x : φ.E X) :
    φ.hom (fun i => ∑ k ∈ s, f k i) x = ∑ k ∈ s, φ.hom (f k) x := by
  rw [← Finset.sum_fn]; exact map_sum (homAt x) f s

theorem hom_eq_zero (h : ∀ᶠ i in I.𝒰, f i = 0) (x : φ.E X) : φ.hom f x = 0 := by rw [hom_congr h, hom_zero]

theorem hom_exact (h : ∀ᶠ i in I.𝒰, ∀ y, g i y = 0 → ∃ x, f i x = y) {y : φ.E X'} (hy : φ.hom g y = 0) :
    ∃ x, φ.hom f x = y := φ.noises.exact h y hy

theorem hom_surjective (h : ∀ᶠ i in I.𝒰, Surjective (f i)) : Surjective (φ.hom f) := fun y =>
  hom_exact (g := fun i => (0 : X' i →+ X' i)) (h.mono fun _ h y _ => h y) (hom_zero y)

theorem hom_eq_zero_of_ker {g : ∀ i, X i →+ X'' i} (h : ∀ᶠ i in I.𝒰, ∀ x, f i x = 0 → g i x = 0) (hx : φ.hom f x = 0) :
    φ.hom g x = 0 := by
  obtain ⟨y, rfl⟩ := hom_exact (f := fun i => (f i).ker.subtype) (.of_forall fun _ y h => ⟨⟨y, h⟩, rfl⟩) hx
  rw [hom_hom]
  exact hom_eq_zero (h.mono fun _ h => AddMonoidHom.ext fun y => h y.1 y.2) _

theorem hom_injective (h : ∀ᶠ i in I.𝒰, Injective (f i)) : Injective (φ.hom f) :=
  (injective_iff_map_eq_zero _).2 fun x hx =>
    (hom_id x).symm.trans (hom_eq_zero_of_ker (h.mono fun _ h => (injective_iff_map_eq_zero _).1 h) hx)

theorem range_hom_le {g : ∀ i, X'' i →+ X' i} (h : ∀ᶠ i in I.𝒰, (f i).range ≤ (g i).range) :
    (φ.hom f).range ≤ (φ.hom g).range := by
  rintro _ ⟨x, rfl⟩
  refine hom_exact (g := fun i => QuotientAddGroup.mk' (g i).range) (.of_forall fun _ y => (QuotientAddGroup.eq_zero_iff y).1) ?_
  rw [hom_hom, hom_eq_zero (h.mono fun _ h => AddMonoidHom.ext fun y => (QuotientAddGroup.eq_zero_iff _).2 (h ⟨y, rfl⟩))]

def both (x : φ.E X) (y : φ.E X') : φ.E fun i => X i × X' i :=
  φ.hom (fun i => .inl (X i) (X' i)) x + φ.hom (fun i => .inr (X i) (X' i)) y

@[simp] theorem fst_both (x : φ.E X) (y : φ.E X') : φ.hom (fun i => .fst (X i) (X' i)) (both x y) = x := by
  simp [both, hom_hom]

@[simp] theorem snd_both (x : φ.E X) (y : φ.E X') : φ.hom (fun i => .snd (X i) (X' i)) (both x y) = y := by
  simp [both, hom_hom]

theorem hom_coprod (f : ∀ i, X i →+ X'' i) (g : ∀ i, X' i →+ X'' i) (z : φ.E fun i => X i × X' i) :
    φ.hom (fun i => (f i).coprod (g i)) z =
      φ.hom f (φ.hom (fun i => .fst (X i) (X' i)) z) + φ.hom g (φ.hom (fun i => .snd (X i) (X' i)) z) := by
  rw [hom_hom, hom_hom, ← hom_add]; rfl

theorem _root_.ShtukaTheory.HasDim.Def.map (h : Def A) (f : ∀ i, X i →+ X' i) : Def (A.map (φ.hom f)) := φ.noises.def_map f h

theorem _root_.ShtukaTheory.HasDim.Def.inf_comap {B : AddSubgroup (φ.E X')} (h : Def A) (k : Def B) (f : ∀ i, X i →+ X' i) :
    Def (A ⊓ B.comap (φ.hom f)) := φ.noises.def_comap f h k

theorem _root_.ShtukaTheory.HasDim.Def.inf_ker (h : Def A) (f : ∀ i, X i →+ X' i) : Def (A ⊓ (φ.hom f).ker) :=
  h.inf_comap HasDim.def_bot f

theorem range_hom (f : ∀ i, X i →+ X' i) : (φ.hom f).range = (φ.hom fun i => QuotientAddGroup.mk' (f i).range).ker := by
  refine le_antisymm ?_ fun y => hom_exact (.of_forall fun _ y => (QuotientAddGroup.eq_zero_iff y).1)
  rintro _ ⟨x, rfl⟩
  rw [AddMonoidHom.mem_ker, hom_hom]
  exact hom_eq_zero (.of_forall fun _ => AddMonoidHom.ext fun y => by simp) _

theorem _root_.ShtukaTheory.HasDim.Def.inf_range (h : Def A) (f : ∀ i, X' i →+ X i) : Def (A ⊓ (φ.hom f).range) :=
  range_hom (φ := φ) f ▸ h.inf_ker _

theorem _root_.ShtukaTheory.HasDim.Def.dim_map (h : Def A) (f : ∀ i, X i →+ X' i) :
    dim (A.map (φ.hom f)) + dim (A ⊓ (φ.hom f).ker) = dim A := φ.noises.dim_map f h

theorem _root_.ShtukaTheory.HasDim.Def.dim_map_le (h : Def A) (f : ∀ i, X i →+ X' i) : dim (A.map (φ.hom f)) ≤ dim A := by
  linarith [h.dim_map f, (h.inf_ker f).dim_nonneg]

theorem _root_.ShtukaTheory.HasDim.Def.dim_map_eq_iff (h : Def A) (f : ∀ i, X i →+ X' i) :
    dim (A.map (φ.hom f)) = dim A ↔ ∀ x ∈ A, φ.hom f x = 0 → x = 0 := by
  have e := h.dim_map f
  refine ⟨fun d x hx z => ((h.inf_ker f).eq_bot (by linarith)).le (AddSubgroup.mem_inf.2 ⟨hx, z⟩), fun i => ?_⟩
  rwa [show A ⊓ (φ.hom f).ker = ⊥ from le_bot_iff.1 fun x hx => i x hx.1 hx.2, HasDim.dim_bot, add_zero] at e

theorem State.def_N (h : φ.State Y) : Def (φ.N Y) := φ.noises.def_N h

theorem State.dim_map_N (h : φ.State Y) (f : ∀ i, X i →+ X' i) : dim ((φ.N Y).map (φ.hom f)) = φ.rk Y f :=
  φ.noises.dim_N f h

theorem State.dim_N (h : φ.State Y) : dim (φ.N Y) = φ.rk Y fun i => .id (X i) := by
  rw [← h.dim_map_N]; congr 1; ext; simp

theorem State.mor_iff (h : φ.State Y) (h' : φ.State Y') : φ.Mor Y Y' f ↔ ∀ x ∈ φ.N Y, φ.hom f x ∈ φ.N Y' :=
  φ.noises.mor_iff f h h'

theorem State.N_le_iff (h : φ.State Y) (h' : φ.State Z) : φ.N Y ≤ φ.N Z ↔ φ.Mor Y Z fun _ => .id _ := by
  simp only [h.mor_iff h', hom_id]; rfl

theorem State.mem_oplus (h : φ.State Y) (h' : φ.State Y') {x : φ.E fun i => X i × X' i} :
    x ∈ φ.N (fun i => (S i).oplus (Y i) (Y' i)) ↔
      φ.hom (fun i => .fst (X i) (X' i)) x ∈ φ.N Y ∧ φ.hom (fun i => .snd (X i) (X' i)) x ∈ φ.N Y' :=
  φ.noises.mem_oplus x h h'

theorem State.map_coprod (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ X'' i) (g : ∀ i, X' i →+ X'' i) :
    (φ.N fun i => (S i).oplus (Y i) (Y' i)).map (φ.hom fun i => (f i).coprod (g i)) =
      (φ.N Y).map (φ.hom f) ⊔ (φ.N Y').map (φ.hom g) := by
  ext z
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := (h.mem_oplus h').1 hx
    exact ⟨_, ⟨_, this.1, rfl⟩, _, ⟨_, this.2, rfl⟩, (hom_coprod ..).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨both x y, (h.mem_oplus h').2 (by simpa using ⟨hx, hy⟩), by simp [hom_coprod]⟩

variable [StateTheory]

theorem State.dim_sup_map (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ X'' i) (g : ∀ i, X' i →+ X'' i) :
    dim ((φ.N Y).map (φ.hom f) ⊔ (φ.N Y').map (φ.hom g)) =
      φ.rk (fun i => (S i).oplus (Y i) (Y' i)) fun i => (f i).coprod (g i) := by
  rw [← h.map_coprod h', (h.oplus h').dim_map_N]

theorem State.dim_sup (h : φ.State Y) (h' : φ.State Z) :
    dim (φ.N Y ⊔ φ.N Z) = φ.rk (fun i => (S i).oplus (Y i) (Z i)) fun i => (AddMonoidHom.id (X i)).coprod (.id _) := by
  rw [← h.dim_sup_map h']; congr 2 <;> ext <;> simp

theorem Box.eq_zero {D : ∀ i, AddSubgroup (X i)} (h : φ.Box Y D) (hf : ∀ᶠ i in I.𝒰, (f i).ker ≤ D i) (hx : x ∈ φ.N Y)
    (z : φ.hom f x = 0) : x = 0 :=
  (h.def_N.dim_map_eq_iff fun i => QuotientAddGroup.mk' (D i)).1 (by rw [h.dim_map_N, h.dim_N, h.rk_quot, h.rk_id]) x hx
    (hom_eq_zero_of_ker (hf.mono fun _ h _ z => (QuotientAddGroup.eq_zero_iff _).2 (h z)) z)

end

variable {x y : φ.Hat R M} {f f' : I → M →ₗ[R] M'}

theorem proj_apply (h : I.Modulus n) (x : φ.Hat R M) : φ.proj n x = (x : φ.limitGroup R M).1 ⟨n, h⟩ := by
  unfold proj; simp only [h, ↓reduceDIte]; rfl

theorem Hat.ext (h : ∀ n, I.Modulus n → φ.proj n x = φ.proj n y) : x = y :=
  Subtype.ext (funext fun n => (proj_apply n.2 x).symm.trans ((h _ n.2).trans (proj_apply n.2 y)))

theorem down_proj (h : I.Modulus n) (le : n' ≤ n) (x : φ.Hat R M) :
    φ.hom (fun i => Res.down R M (n i) (n' i)) (φ.proj n x) = φ.proj n' x := by
  rw [proj_apply h, proj_apply (h.mono le)]
  exact (x : φ.limitGroup R M).2 ⟨n, h⟩ ⟨n', h.mono le⟩ le

theorem proj_act (n : I → ℕ) (f : I → M →ₗ[R] M') (x : φ.Hat R M) :
    φ.proj n (φ.act f x) = φ.hom (fun i => Res.map (n i) (f i)) (φ.proj n x) := by
  by_cases h : I.Modulus n
  · rw [proj_apply h, proj_apply h]; rfl
  · simp [proj, h]

theorem proj_eq_zero_of_le (h : I.Modulus n) (le : n' ≤ n) (z : φ.proj n x = 0) : φ.proj n' x = 0 := by
  rw [← down_proj h le, z, map_zero]

@[simp] theorem act_id (x : φ.Hat R M) : φ.act (fun _ => .id) x = x := Hat.ext fun _ _ => by simp [proj_act]

@[simp] theorem act_one (x : φ.Hat R M) : φ.act (fun _ => 1) x = x := act_id x

theorem act_act (g : I → M' →ₗ[R] M'') (f : I → M →ₗ[R] M') (x : φ.Hat R M) :
    φ.act g (φ.act f x) = φ.act (fun i => g i ∘ₗ f i) x :=
  Hat.ext fun _ _ => by simp only [proj_act, hom_hom, Res.map_comp]

theorem act_add (f f' : I → M →ₗ[R] M') (x : φ.Hat R M) : φ.act (fun i => f i + f' i) x = φ.act f x + φ.act f' x :=
  Hat.ext fun _ _ => by simp only [proj_act, map_add, Res.map_add, hom_add]

def actAt (x : φ.Hat R M) : (I → M →ₗ[R] M') →+ φ.Hat R M' := .mk' (φ.act · x) fun f g => act_add f g x

@[simp] theorem act_zero (x : φ.Hat R M) : φ.act (fun _ => (0 : M →ₗ[R] M')) x = 0 := (actAt x).map_zero

theorem act_neg (f : I → M →ₗ[R] M') (x : φ.Hat R M) : φ.act (fun i => -f i) x = -φ.act f x := (actAt x).map_neg f

theorem act_sub (f f' : I → M →ₗ[R] M') (x : φ.Hat R M) : φ.act (fun i => f i - f' i) x = φ.act f x - φ.act f' x :=
  (actAt x).map_sub f f'

theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → I → M →ₗ[R] M') (x : φ.Hat R M) :
    φ.act (fun i => ∑ k ∈ s, f k i) x = ∑ k ∈ s, φ.act (f k) x := by
  rw [← Finset.sum_fn]; exact map_sum (actAt x) f s

theorem act_ext (h : ∀ i y, f i y = f' i y) (x : φ.Hat R M) : φ.act f x = φ.act f' x := by
  rw [show f = f' from funext fun i => LinearMap.ext (h i)]

theorem act_null (h : I.Null R f) (x : φ.Hat R M) : φ.act f x = 0 :=
  Hat.ext fun _ hn => by rw [proj_act, hom_eq_zero (h.res_map hn), map_zero]

theorem act_congr_null (h : I.Null R fun i => f i - f' i) : φ.act f = φ.act f' :=
  AddMonoidHom.ext fun x => sub_eq_zero.1 ((act_sub ..).symm.trans (act_null h x))

theorem act_congr (h : ∀ᶠ i in I.𝒰, f i = f' i) : φ.act f = φ.act f' :=
  act_congr_null (Index.Null.zero.congr (h.mono fun _ h => by simp [h]))

theorem smul_def (m : I → ℤ) (x : φ.Hat R M) : m • x = φ.act (fun i => m i • .id) x := rfl

theorem act_zsmul (m : I → ℤ) (f : I → M →ₗ[R] M') (x : φ.Hat R M) : φ.act (fun i => m i • f i) x = m • φ.act f x := by
  rw [smul_def, act_act]; rfl

theorem act_smul (m : I → ℤ) (f : I → M →ₗ[R] M') (x : φ.Hat R M) : φ.act f (m • x) = m • φ.act f x := by
  rw [← act_zsmul, smul_def, act_act]; exact act_ext (by simp) x

instance : Module (I → ℤ) (φ.Hat R M) where
  one_smul x := by simp [smul_def]
  mul_smul m m' x := by rw [smul_def m', ← act_zsmul]; exact act_ext (by simp [mul_smul]) x
  smul_zero _ := map_zero (φ.act _)
  smul_add _ := map_add (φ.act _)
  add_smul m m' x := by simp only [smul_def, Pi.add_apply, add_smul, act_add]
  zero_smul x := by simp [smul_def]

theorem const_smul (k : ℤ) (x : φ.Hat R M) : (fun _ : I => k) • x = k • x := Int.cast_smul_eq_zsmul (I → ℤ) k x

theorem smul_congr (h : ∀ᶠ i in I.𝒰, m i = m' i) (x : φ.Hat R M) : m • x = m' • x := by
  rw [smul_def, smul_def, act_congr (h.mono fun _ h => by rw [h])]

theorem proj_pow_smul (n : I → ℕ) (x : φ.Hat R M) : φ.proj n ((fun i => (Adic.L R : ℤ) ^ n i) • x) = 0 := by
  rw [smul_def, proj_act]
  exact hom_eq_zero (.of_forall fun i => Res.map_eq_zero.2 fun y => ⟨y, by simp [← Int.cast_smul_eq_zsmul R]⟩) _

theorem map_act_proj (A : AddSubgroup (φ.Hat R M)) (f : I → M →ₗ[R] M') (n : I → ℕ) :
    (A.map (φ.act f)).map (φ.proj n) = (A.map (φ.proj n)).map (φ.hom fun i => Res.map (n i) (f i)) := by
  rw [AddSubgroup.map_map, AddSubgroup.map_map]; congr 1; ext x; exact proj_act n f x

theorem map_proj_down (A : AddSubgroup (φ.Hat R M)) (h : I.Modulus n) (le : n' ≤ n) :
    (A.map (φ.proj n)).map (φ.hom fun i => Res.down R M (n i) (n' i)) = A.map (φ.proj n') := by
  rw [AddSubgroup.map_map]; congr 1; ext x; exact down_proj h le x

theorem mem_ball {Y : ∀ i, (S i).Boxes R M} : x ∈ φ.ball Y τ ↔
    ∀ n t, I.Modulus n → t ≤ n → I.PowSize R t (max τ 0) → φ.proj n x ∈ φ.N fun i => Y i (n i) (t i) := by
  simp only [ball, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

end Fibre
end ShtukaTheory
