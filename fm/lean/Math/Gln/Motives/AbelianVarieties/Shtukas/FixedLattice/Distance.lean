import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.FrobeniusRing
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Filter Module TensorProduct Fibre

variable [StateTheory] [ElementFunctorNoiseTheory] {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R]

section
variable {M : Type} [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M] {Y : ∀ i, (S i).Boxes R M}

abbrev hatModule : Module (I → End R M) (φ.Hat R M) where
  smul f := φ.act f
  one_smul := act_one
  mul_smul f g x := (act_act f g x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  add_smul := act_add
  zero_smul := act_zero

attribute [local instance] hatModule

theorem sized_iff (l : φ.IsLattice Y) {x : I → End R M} {b : ℝ} : Sized (φ.ball Y) x b ↔ φ.Bdd Y Y x b :=
  (ElementFunctorNoiseTheory.bdd_iff l l).symm

def latticeFiltration (l : φ.IsLattice Y) : FilteredSubgroupSystem (I → End R M) (φ.Hat R M) where
  r := finrank R M
  N := φ.ball Y
  D := φ.Inside Y
  dim := φ.hdim
  mono := l.balls.mono
  zero := l.balls.nonpos le_rfl
  ball := l.inside
  le := Inside.le
  sup := Inside.sup
  map p h := p.map l ((sized_iff l).1 h)
  comap p q h := p.inf_comap q ((sized_iff l).1 h)
  modular := Inside.modular
  dim_mono := Inside.hatDimension_mono
  dim_map p h := p.hdim_map_add_hdim_inf_ker l ((sized_iff l).1 h)
  dim_ball := l.balls.hdim

theorem int_smul (m : I → ℤ) (y : φ.Hat R M) : (fun i => (m i : End R M)) • y = m • y := act_ext (by simp) y

theorem arith_pile_of_isLattice [IsDomain R] [IsPrincipalIdealRing R] (l : φ.IsLattice Y) : (latticeFiltration l).Arith where
  rank := rfl
  sized s _ y h := int_smul _ y ▸ l.smul_mem s h
  isInt s := ⟨s.int_nonneg, fun x => funext fun i => Int.cast_commute _ (x i),
    fun _ y h => int_smul _ y ▸ l.smul_mem s.int_sizeLE h, fun h => by simp only [int_smul]; exact l.balls.divide s h,
    fun h k => l.balls.cancel s h (by rwa [int_smul] at k)⟩
  congr e y := DFunLike.congr_fun (act_congr (φ := φ) e) y
  dim_range {x b τ n} s r pos := by
    obtain ⟨k, hk⟩ := exists_const r
    obtain ⟨f, e⟩ := I.skolem (α := fun _ => ((Fin k → R) →ₗ[R] M) × (M →ₗ[R] Fin k → R))
      (P := fun i f => f.1 ∘ₗ f.2 = x i) (hk.mono fun i e =>
        let c := (finBasisOfFinrankEq R _ e).equivFun
        ⟨((x i).range.subtype ∘ₗ c.symm.toLinearMap, c.toLinearMap ∘ₗ (x i).rangeRestrict),
          LinearMap.ext fun y => congrArg Subtype.val (c.symm_apply_apply _)⟩)
    obtain ⟨i, a, b⟩ := (r.and hk).exists
    refine (((l.inside τ).map l ((sized_iff l).1 s)).hdim_le_finrank_mul_of_le_range (fun i => (f i).1) pos ?_ ?_).trans ?_
    · rintro _ ⟨y, h, rfl⟩; exact s _ _ h
    · rintro _ ⟨y, -, rfl⟩; exact ⟨φ.act (fun i => (f i).2) y, by rw [act_act, act_congr e]⟩
    · gcongr; simpa [b] using a

theorem dim_of_rank [IsDomain R] [IsPrincipalIdealRing R] (l : φ.IsLattice Y) {m : I → ℤ} {μ α γ : I → End R M} {b d T ν : ℝ}
    {n t : I → ℕ} (hm : I.IntSize m b) (key : (latticeFiltration l).rank μ b α = d) (eμ : μ = fun i => (m i : End R M)) (bα : φ.Bdd Y Y α b)
    (e : ∀ᶠ i in I.𝒰, m i • γ i = α i) (hn : I.PowSize R n ν) (ht : I.PowSize R t T) (le : t ≤ n) (hT : b ≤ T) (hν : T + b ≤ ν) :
    dim ((φ.N fun i => Y i (n i) (t i)) ⊓ (φ.N fun i => Y i (n i) (t i)).comap (φ.hom fun i => Res.map (n i) (γ i))) =
      finrank R M * T - d := by
  subst eμ key
  have b0 := hm.int_nonneg
  have eα (y) : φ.act α y = m • φ.act γ y := by rw [← act_zsmul, act_congr e]
  have int := (arith_pile_of_isLattice l).isInt hm
  have o : α ∈ (latticeFiltration l).ops := ⟨b, (sized_iff l).2 bα⟩
  have ins : φ.Inside Y (φ.ball Y T ⊓ ((latticeFiltration l).mult fun i => (m i : End R M)).comap (op _ α)) := int.loc.comap o (l.inside T)
  rw [← int.gap_eq o hT, FilteredSubgroupSystem.gap, (latticeFiltration l).dim_ball (by linarith)]
  refine .trans (congrArg dim ?_) ((ins.dim_proj hn (inf_le_left.trans (l.balls.mono (by linarith)))).trans
    (sub_sub_cancel (finrank R M * T) _).symm)
  rw [← l.balls.map_proj hn.modulus le ht]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨y, hy, rfl⟩, z, hz, k⟩
    refine ⟨y, ⟨hy, FilteredSubgroupSystem.mem_mult.2 ⟨z, ⟨T, hz⟩, (int_smul m z).trans (.trans (sub_eq_zero.1 ?_) (eα y).symm)⟩⟩, rfl⟩
    refine l.eq_zero hn (sub_mem (l.smul_mem hm.int_sizeLE hz) (eα y ▸ bα.mem l l hy)) hν ?_
    rw [← smul_sub, Fibre.smul_def, proj_act, map_sub, proj_act, k, sub_self, map_zero]
  · rintro _ ⟨y, ⟨hy, k⟩, rfl⟩
    obtain ⟨z, ⟨_, hz⟩, k⟩ := FilteredSubgroupSystem.mem_mult.1 k
    obtain rfl : z = φ.act γ y := Fibre.smul_injective hm ((int_smul m z).symm.trans (k.trans (eα y)))
    exact ⟨⟨y, hy, rfl⟩, _, l.balls.cancel hm hz (eα y ▸ bα.mem l l hy), proj_act ..⟩

end

attribute [local instance] hatModule

variable {O₁ O₂ : Type} [Ring O₁] [Algebra R O₁] [Ring O₂] [Algebra R O₂]

variable (φ) in
structure Acts (Y : ∀ i, (S i).Boxes R (O₁ ⊗[R] O₂)) (z : I → O₁) (w : I → O₂) (c : ℝ) : Prop where
  left₁ : φ.Bdd Y Y (fun i => sides R (z i) 1 1 1) c
  right₁ : φ.Bdd Y Y (fun i => sides R 1 (z i) 1 1) c
  left₂ : φ.Bdd Y Y (fun i => sides R 1 1 (w i) 1) c
  right₂ : φ.Bdd Y Y (fun i => sides R 1 1 1 (w i)) c

variable [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] [Free R O₁] [Module.Finite R O₁] [Free R O₂] [Module.Finite R O₂]

theorem distance {Y : ∀ i, (S i).Boxes R (O₁ ⊗[R] O₂)} (l : φ.IsLattice Y) {q n t : I → ℕ} {a T ν : ℝ}
    (hq : I.HasSize (fun i => q i) a) (pos : 0 < a) {F F' : I → O₁} {G G' : I → O₂} {C t₁ t₂ : ℕ}
    {γ : I → End R (O₁ ⊗[R] O₂)} (h : ∀ᶠ i in I.𝒰, Ordinary R C (q i) (F i) (F' i) t₁ ∧ Ordinary R C (q i) (G i) (G' i) t₂ ∧
      (q i ^ 2 : ℤ) • γ i = sides R (F i) (F' i) (G i) (G' i))
    (u : Acts φ Y F G (a / 2)) (u' : Acts φ Y F' G' (a / 2)) (hn : I.PowSize R n ν) (ht : I.PowSize R t T) (le : t ≤ n)
    (hT : 2 * a ≤ T) (hν : T + 2 * a ≤ ν) :
    dim ((φ.N fun i => Y i (n i) (t i)) ⊓ (φ.N fun i => Y i (n i) (t i)).comap (φ.hom fun i => Res.map (n i) (γ i))) =
      finrank R (O₁ ⊗[R] O₂) * T - speed R O₁ O₂ t₁ t₂ * a := by
  classical
  obtain ⟨j, o, e⟩ : ∃ j : I → I, (∀ i, Ordinary R C (q (j i)) (F (j i)) (F' (j i)) t₁ ∧
      Ordinary R C (q (j i)) (G (j i)) (G' (j i)) t₂) ∧ ∀ᶠ i in I.𝒰, j i = i := by
    obtain ⟨k, a, b, -⟩ := h.exists
    exact ⟨fun i => if Ordinary R C (q i) (F i) (F' i) t₁ ∧ Ordinary R C (q i) (G i) (G' i) t₂ then i else k,
      fun i => by dsimp only; split_ifs with c; exacts [c, ⟨a, b⟩], h.mono fun i e => by simp [e.1, e.2.1]⟩
  have hq' : I.HasSize (fun i => q (j i)) a := hq.congr (e.mono fun i e => by rw [e])
  have mem {x : I → End R (O₁ ⊗[R] O₂)} {c} (b : φ.Bdd Y Y x c) : (fun i => x (j i)) ∈ (latticeFiltration l).ops :=
    ⟨c, (sized_iff l).2 (b.of_eq (e.mono fun i e => by rw [e]))⟩
  have bα : φ.Bdd Y Y (fun i => sides R (F i) (F' i) (G i) (G' i)) ((2 : ℕ) * a) :=
    (((u.left₁.comp u'.right₁ l l l).comp u.left₂ l l l).comp u'.right₂ l l l).cast
      (fun i z => by simp only [← End.mul_eq_comp, sides_mul, mul_one, one_mul]) (by push_cast; linarith)
  have key := rank_sides (arith_pile_of_isLattice l) hq' pos (fun i => (o i).1) (fun i => (o i).2)
    (by rintro _ (rfl | rfl); exacts [⟨(mem u.left₁ :), (mem u.right₁ :)⟩, ⟨(mem u'.left₁ :), (mem u'.right₁ :)⟩])
    (by rintro _ (rfl | rfl); exacts [⟨(mem u.left₂ :), (mem u.right₂ :)⟩, ⟨(mem u'.left₂ :), (mem u'.right₂ :)⟩])
  exact dim_of_rank l (m := fun i => q (j i) ^ 2) (by simpa [Index.IntSize] using hq'.pow 2) key (by funext i; simp)
    (bα.of_eq (e.mono fun i e => by rw [e])) ((h.and e).mono fun i e => by rw [e.2, e.1.2.2]) hn ht le (by simpa) (by simpa)

end ShtukaTheory.Speed
