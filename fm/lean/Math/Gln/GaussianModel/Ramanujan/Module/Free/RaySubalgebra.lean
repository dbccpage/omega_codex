import Gln.GaussianModel.Ramanujan.Module.Free.TotalModule
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Axes MvPolynomial Function Tot DirectSum

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {p r : ℕ} (𝔸 : Axes 𝒜 r)

theorem toSpace_X (i) : 𝔸.toSpace.ring (X i) = 𝔸.x i := 𝔸.toSpace.ring_x i

variable (p) in
structure Ray (g : G) where
  V : (Sp p r).Mod
  of (n : ℤ) : B →+ V
  sum : V →+ B
  of_mem (n : ℤ) (b) : of n b ∈ V.deg n
  sum_of {n : ℤ} {b} : b ∈ 𝒜 (n • 𝔸.h + g) → sum (of n b) = b
  exists_of {n : ℤ} {v} : v ∈ V.deg n → ∃ b ∈ 𝒜 (n • 𝔸.h + g), of n b = v
  of_mul (n i b) : of (n + 1) (𝔸.x i * b) = red p (X i) • of n b

def rayGr [Module (ZMod p) B] (g : G) : GradedModules r (ZMod p) :=
  .mk' (fun n => .of _ (𝒜 (n • 𝔸.h + g))) (fun a b x hx => ModuleCat.ofHom <| AddMonoidHom.toZModLinearMap p <|
    .mk' (fun y => ⟨𝔸.toSpace.ring x * y, by
      convert SetLike.mul_mem_graded (𝔸.toSpace.mem _ x hx) y.2 using 2; simp only [toSpace_deg, zmultiplesHom_apply]; module⟩)
      fun _ _ => Subtype.ext (mul_add ..))
    (fun _ _ x y _ _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| show 𝔸.toSpace.ring _ * z = _ * z.1 + _ * z.1 by rw [map_add, add_mul])
    (fun _ _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| show 𝔸.toSpace.ring _ * z = z.1 by rw [map_one, one_mul])
    fun _ _ _ x y _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <|
      show 𝔸.toSpace.ring _ * z = _ * (_ * z.1) by rw [map_mul, mul_assoc]

@[irreducible] def ray (hp : (p : B) = 0) (g : G) : Ray p 𝔸 g :=
  letI : Module (ZMod p) B := AddCommGroup.zmodModule fun _ => by simp [hp]
  { V := tot p (rayGr (p := p) 𝔸 g)
    of n := (Tot.of p (rayGr 𝔸 g) n).toAddMonoidHom.comp 
      ((DFinsupp.evalAddMonoidHom (β := fun g => 𝒜 g) (n • 𝔸.h + g)).comp (decomposeAddEquiv 𝒜).toAddMonoidHom)
    sum := desc p _ fun n => AddSubgroupClass.subtype (𝒜 (n • 𝔸.h + g))
    of_mem _ _ := ⟨_, rfl⟩
    sum_of h := (desc_of ..).trans (decompose_of_mem_same 𝒜 h)
    exists_of := by
      rintro n _ ⟨⟨b, h⟩, rfl⟩
      exact ⟨b, h, congrArg (Tot.of p (rayGr 𝔸 g) n) (Subtype.ext (decompose_of_mem_same 𝒜 h))⟩
    of_mul n i b := by
      refine .trans (congrArg (Tot.of p (rayGr 𝔸 g) _) (Subtype.ext ?_)) (X_smul rfl i _).symm
      change (decompose 𝒜 (𝔸.x i * b) ((n + 1) • 𝔸.h + g) : B) = 𝔸.toSpace.ring (decompose (spaceDeg r) (X i) (n + 1 - n)) * decompose 𝒜 b (n • 𝔸.h + g)
      rw [decompose_of_mem_same _ (X_mem i rfl), toSpace_X, ← coe_decompose_mul_add_of_left_mem 𝒜 (𝔸.mem i),
        show (n + 1) • 𝔸.h + g = 𝔸.h + (n • 𝔸.h + g) by module] }

theorem irr_eq : (Sp p r).irr = .span (.range fun i => red p (X i)) :=
  show ∏ _ : Unit, Ideal.span (X (R := ZMod p) (σ := Fin (r + 1)) '' .univ) = .span (.range fun i => MvPolynomial.map _ (X i)) by simp

variable (p r) in
abbrev coords : (Sp p r).System (Fin (r + 1)) :=
  ⟨(1 : ℤ), fun i => red p (X i), fun i => red_mem p ((space r).mem i), irr_eq.le.trans Ideal.le_radical⟩

namespace Ray
variable {𝔸} {g : G} (ρ : Ray p 𝔸 g) {n : ℤ}

theorem bijOn (n : ℤ) : Set.BijOn ρ.sum (ρ.V.deg n) (𝒜 (n • 𝔸.h + g)) :=
  Set.InvOn.bijOn (f' := ρ.of n) ⟨fun _ h => by obtain ⟨b, hb, rfl⟩ := ρ.exists_of h; rw [ρ.sum_of hb], fun _ => ρ.sum_of⟩
    (fun _ h => by obtain ⟨b, hb, rfl⟩ := ρ.exists_of h; rwa [ρ.sum_of hb]) fun b _ => ρ.of_mem n b

theorem sum_smul (x) (v : ρ.V) : ρ.sum (red p x • v) = 𝔸.toSpace.ring x * ρ.sum v := by
  induction x using MvPolynomial.induction_on generalizing v with
  | C c => simp only [eq_intCast, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]
  | add x y hx hy => simp only [add_smul, map_add, add_mul, hx, hy]
  | mul_X x i hx =>
    rw [map_mul, mul_smul, hx, map_mul, mul_assoc, toSpace_X]
    congr 1
    induction v using ρ.V.induction with
    | add x y a b => simp only [smul_add, map_add, mul_add, a, b]
    | mem n v h =>
      change ℤ at n
      obtain ⟨b, hb, rfl⟩ := ρ.exists_of h
      rw [← ρ.of_mul, ρ.sum_of hb, ρ.sum_of (by convert SetLike.mul_mem_graded (𝔸.mem i) hb using 2; module)]

theorem H_eq_bot_iff (ρ : Ray 0 𝔸 0) {k : Type} [CommRing k] {Y : Variety k} (S : Y.System (Fin (r + 1))) (irr : ∀ i, S.val i ∈ Y.irr.radical)
    {M : Y.Mod} (u : ℤ → B →+ M) (bij : ∀ n, Set.BijOn (u n) (𝒜 (n • 𝔸.h + 0)) (M.deg (n • S.deg)))
    (mul : ∀ n i b, u (n + 1) (𝔸.x i * b) = S.val i • u n b) (i : ℕ) (n : ℤ) : (ρ.V.H i).deg n = ⊥ ↔ (M.H i).deg (n • S.deg) = ⊥ := by
  let φ : Poly 0 r →+* Y.A := S.map.ring.comp (MvPolynomial.map (Int.castRingHom k))
  have hφ (i) : φ (red 0 (X i)) = S.val i :=
    (congrArg φ (map_X ..)).trans ((congrArg S.map.ring (map_X (Int.castRingHom k) i)).trans (aeval_X ..))
  have e : (Sp 0 r).irr.map φ = .span (.range S.val) := by simp only [irr_eq, Ideal.map_span, ← Set.range_comp, comp_def, hφ]
  let f : Variety.Map Y (Sp 0 r) := ⟨φ, S.map.deg, fun {_ x} h => S.map.map_mem fun d n => h fun e =>
    n ((coeff_map (Int.castRingHom k) x d).trans ((congrArg _ e).trans (map_zero _))), e ▸ S.irr_le⟩
  let w : ρ.V →+ M := ρ.V.addOfParts fun n => (u n).comp (ρ.sum.comp (Submodule.subtype _).toAddMonoidHom)
  have hw {n : ℤ} {v} (h : v ∈ ρ.V.deg n) : w v = u n (ρ.sum v) := Variety.Mod.addOfParts_apply _ h
  have lin (x) (v : ρ.V) : w (x • v) = φ x • w v := by
    obtain ⟨x, rfl⟩ := red_surjective 0 x
    induction x using MvPolynomial.induction_on generalizing v with
    | C c => simp only [eq_intCast, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul]
    | add x y hx hy => simp only [add_smul, map_add, hx, hy]
    | mul_X x i hx =>
      rw [map_mul, mul_smul, hx, map_mul, mul_smul, hφ]
      congr 1
      induction v using ρ.V.induction with
      | add x y a b => simp only [smul_add, map_add, a, b]
      | mem n v h =>
        change ℤ at n
        rw [hw h, hw (n := n + 1) (ρ.V.smul_mem' ((coords 0 r).mem i) h (add_comm 1 n)), ρ.sum_smul, toSpace_X, mul]
  have b := f.mapH_bijOn (e.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 irr))) (M := ρ.V) (N := M) ⟨w.toAddHom, lin⟩
    (fun n => ((bij n).comp (ρ.bijOn n)).congr fun _ h => (hw h).symm) i n
  simp only [← Submodule.subsingleton_iff_eq_bot]
  exact (b.equiv _).subsingleton_congr

theorem H_eq_bot (ρ₀ : Ray 0 𝔸 0) (ρ : Ray p 𝔸 0) {i : ℕ} (h : (ρ₀.V.H i).deg n = ⊥) : (ρ.V.H i).deg n = ⊥ := by
  have e (n : ℤ) : n • (coords p r).deg = n := mul_one n
  refine e n ▸ (ρ₀.H_eq_bot_iff (coords p r) (fun i => Ideal.le_radical (irr_eq.ge (Ideal.subset_span ⟨i, rfl⟩))) ρ.of (fun n => ?_) ρ.of_mul i n).1 h
  rw [e]
  exact ⟨fun b _ => ρ.of_mem n b, Set.LeftInvOn.injOn (f₁' := ρ.sum) fun _ => ρ.sum_of, fun _ => ρ.exists_of⟩

end Ray
end RamanujanBound.Free
