import Gln.GaussianModel.Ramanujan.Lattice.InvariantForms

noncomputable section

namespace RamanujanBound.Pair

open Filter MvPolynomial
open scoped MatrixGroups

variable {F : Local} {k ι : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b e d : ℕ} (Γ : Subgroup SL(n, F.K)) {z w : Pair F k n}

def stratum (z : Pair F k n) : Quotient (MulAction.orbitRel Γ (Lat F.O F.K n × Lat F.O F.K n)) := ⟦(z.bot, z.top)⟧

theorem stratum_eq : stratum Γ z = stratum Γ w ↔ ∃ γ ∈ Γ, (γ • w).Near z ∧ z.Near (γ • w) := by
  rw [stratum, stratum, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists]
  simp only [Near, between_iff, bot_smul, top_smul, Subgroup.mk_smul, Prod.smul_mk, Prod.mk.injEq, le_antisymm_iff (α := Lat F.O F.K n)]
  exact exists_congr fun _ => by tauto

variable [IsSmallLattice Γ]

instance : Finite (Set.range (stratum (k := k) Γ)) := by
  obtain ⟨S, h⟩ := exists_components k Γ
  refine (S.finite_toSet.biUnion fun B _ => (Finset.Icc (B.scale 1) B).finite_toSet.image fun A => ⟦(A, B)⟧).subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨γ, g, s⟩ := h z _ z.on_top
  exact Set.mem_biUnion s ⟨γ • z.bot, by simp [← Lat.sl_smul_scale, z.scale_top_le, z.between.le], Quotient.sound ⟨⟨γ, g⟩, rfl⟩⟩

structure Coordinates (a b e : ℕ) (c : ι → Marked F k n → k) : Prop where
  pos : 0 < b
  modular (i : ι) : IsModular Γ (F.p ^ e * a) (F.p ^ e * b) (c i)
  plucker : ∃ S : Finset (Lat F.O F.K n), (∀ z : Pair F k n, ∃ γ ∈ Γ, ∃ B ∈ S, (γ • z).LiesOnComponent₂ B) ∧
    ∀ B ∈ S, ∃ (κ : Type) (_ : Finite κ) (c' : κ → _) (j : κ → ι), Embeds {z | z.LiesOnComponent₂ B} a b c' ∧ ∀ l m, m.pair.LiesOnComponent₂ B → c (j l) m = c' l m ^ F.p ^ e
  peak (m : Marked F k n) : ∃ i, c i m ≠ 0 ∧ ∀ m', c i m' ≠ 0 → ∃ γ ∈ Γ, m.pair.Near (γ • m'.pair)
  parameters : ∃ I : Fin n → Finset ι, ∀ m, ∃ l, ∑ i ∈ I l, c i m ≠ 0

variable (k) in
theorem exists_coordinates (l : a < b) (l' : b < F.q * a) : ∃ (ι : Type) (_ : Finite ι) (e : ℕ) (c : ι → Marked F k n → k), Coordinates Γ a b e c := by
  obtain ⟨S, s⟩ := exists_components k Γ
  choose κ _ c h using fun B : S => exists_embeds (k := k) l l' B.1
  obtain ⟨e, p, q⟩ := ((eventually_all.2 fun x : Σ B, κ B => ((h x.1).isForm x.2).eventually_modular Γ l l').and
    (eventually_all.2 fun x => eventually_peak Γ l l' (Set.rangeSplitting (stratum (k := k) Γ) x))).exists
  choose f u v using p
  choose g u' p q using q
  have ne (m : Marked F k n) : g (Set.rangeFactorization _ m.pair) m ≠ 0 := by
    obtain ⟨γ, i, x, y⟩ := (stratum_eq Γ).1 (Set.apply_rangeSplitting _ (Set.rangeFactorization _ m.pair))
    exact (u' _).invariant γ i m ▸ p _ _ x y
  have _ := Fintype.ofFinite (Set.range (stratum (k := k) Γ))
  let size (z : Pair F k n) := z.top.level - z.bot.level
  refine ⟨_, inferInstance, e, Sum.elim f g, l.pos, Sum.rec u u', ⟨S, fun z => (s z _ z.on_top).imp fun _ g => ⟨g.1, _, g.2, on_smul.2 z.on_top⟩,
    fun B m => ⟨_, inferInstance, _, (.inl ⟨⟨B, m⟩, ·⟩), h ⟨B, m⟩, fun l => v ⟨_, l⟩⟩⟩, fun m => ⟨.inr _, ne m, fun m' z => ?_⟩,
    fun i => .map .inr {x | size (Set.rangeSplitting _ x) = i + 1}, fun m => ?_⟩
  all_goals obtain ⟨γ, i, x, y⟩ := (stratum_eq Γ).1 (Set.apply_rangeSplitting _ (Set.rangeFactorization _ m.pair))
  · obtain ⟨δ, j, z⟩ := q _ _ z
    exact ⟨γ⁻¹ * δ, mul_mem (inv_mem i) j, (near_smul (γ := γ)).1 (by simpa [mul_smul] using x.trans z)⟩
  have := Lat.level_mono m.pair.scale_top_le
  have := And.intro m.pair.between.level_le m.pair.between.le_level
  have le {z w : Pair F k n} (h : z.Near w) := (between_iff.1 h).imp Lat.level_mono Lat.level_mono
  have := And.intro (le x) (le y)
  simp only [top_smul, bot_smul, Lat.level_sl_smul, Lat.level_scale] at *
  refine ⟨⟨(size m.pair - 1).toNat, by grind⟩, ?_⟩
  rw [Finset.sum_map, Finset.sum_eq_single_of_mem (Set.rangeFactorization _ m.pair) (by grind) fun x s => not_imp_comm.1 fun z => ?_]
  · exact ne m
  obtain ⟨δ, j, z⟩ := q _ _ z
  have := le z
  simp only [top_smul, bot_smul, Lat.level_sl_smul] at this
  refine Subtype.ext ((Set.apply_rangeSplitting _ x).symm.trans ((stratum_eq Γ).2 ⟨δ, j, between_iff.2
    ⟨(Lat.eq_of_level_le (between_iff.1 z).1 ?_).ge, (Lat.eq_of_level_le (between_iff.1 z).2 ?_).ge⟩, z⟩)) <;>
    simp only [top_smul, bot_smul, Lat.level_sl_smul] <;> grind

namespace Coordinates

variable {Γ} {c : ι → Marked F k n → k} (h : Coordinates Γ a b e c) {m m' : Marked F k n} {A B : Lat F.O F.K n} {f : Marked F k n → k}
include h

omit [IsSmallLattice Γ]

theorem exists_between (z : ∀ i, c i m ≠ 0 → ∃ m', m'.pair.Between A B ∧ c i m' ≠ 0) : ∃ γ ∈ Γ, (γ • m.pair).Between A B := by
  obtain ⟨i, p, q⟩ := h.peak m
  obtain ⟨m', o, z⟩ := z i p
  obtain ⟨γ, g, x⟩ := q m' z
  exact ⟨γ⁻¹, inv_mem g, smul_between.2 (x.between (by simpa))⟩

theorem inj (e : ∀ i, c i m = c i m') : ∃ γ ∈ Γ, γ • m.pair = m'.pair := by
  obtain ⟨S, s, p⟩ := h.plucker
  obtain ⟨δ, d, B, s, o'⟩ := s m'.pair
  obtain ⟨γ, g, o⟩ := h.exists_between (m := m) fun i z => ⟨δ • m', o', by rwa [(h.modular i).2 δ d, ← e]⟩
  obtain ⟨κ, _, c', j, p, q⟩ := p B s
  have := F.charP_closed k
  refine ⟨δ⁻¹ * γ, mul_mem (inv_mem d) g, ?_⟩
  rw [mul_smul, inv_smul_eq_iff]
  exact p.inj (m := γ • m) (m' := δ • m') o o' fun l => iterateFrobenius_inj k F.p _ <|
    (q l _ o).symm.trans (.trans (by rw [(h.modular _).2 γ g, (h.modular _).2 δ d, e]) (q l _ o'))

variable [Finite ι]

theorem exists_cones : ∃ S : Finset (Lat F.O F.K n), (∀ z : Pair F k n, ∃ γ ∈ Γ, ∃ B ∈ S, (γ • z).LiesOnComponent₂ B) ∧ ∀ B ∈ S,
    (space F k ι).Closed {x | x ≠ 0 → ∃ m, m.pair.LiesOnComponent₂ B ∧ (c · m) = x} ∧ ∀ d > 0, ∀ f, IsForm .univ (d * a) (d * b) f →
      ∃ φ ∈ (space F k ι).ring, φ 0 = 0 ∧ ∀ m, m.pair.LiesOnComponent₂ B → φ (c · m) = f m := by
  refine h.plucker.imp fun S => .imp_right fun p B s => ?_
  obtain ⟨κ, _, c', j, p, q⟩ := p B s
  have := F.charP_closed k
  choose ρ r u using fun l => Affine.exists_root (coord_mem (F := F) (k := k) (j l)) e
  have v {m} (o : m.pair.LiesOnComponent₂ B) (l) : ρ l (c · m) = c' l m := iterateFrobenius_inj k F.p e ((congrFun (u l) _).trans (q l m o))
  have z (l) : ρ l 0 = 0 := by simpa using congrFun (u l) 0
  have key {d f} (l : 0 < d) (w : IsForm .univ (d * a) (d * b) f) :
      ∃ φ : (κ → k) → k, (fun x => φ (ρ · x)) ∈ (space F k ι).ring ∧ φ 0 = 0 ∧ ∀ m, m.pair.LiesOnComponent₂ B → φ (c' · m) = f m := by
    replace w := w.mono {z : Pair F k n | z.LiesOnComponent₂ B}.subset_univ
    obtain ⟨e, _, g⟩ := p.eventually_eval h.pos (closed_between _ _) le_rfl l w
    obtain ⟨G, o, g⟩ := exists_homogeneous (d := F.p ^ e * d) p.isForm h.pos (w.pow (F.p ^ e)).of_eq g
    choose φ y using fun x => IsAlgClosed.exists_pow_nat_eq (G.eval x) (pow_pos F.p_pos e)
    refine ⟨φ, Affine.of_pow _ (e := e) ?_, ?_, fun m o => iterateFrobenius_inj k F.p e ((y _).trans (g m o))⟩
    · simp only [Pi.pow_def, y, eval_eq]
      exact fun_sum_mem fun _ => Subalgebra.mul_mem _ (Affine.const _ _) (fun_prod_mem fun l => pow_mem (r l) _)
    · simpa [constantCoeff_eq, o.coeff_eq_zero (d := 0) (by simp [l.ne'])] using y 0
  refine ⟨?_, fun d l f w => let ⟨φ, r, x, y⟩ := key l w; ⟨_, r, by simp only [z]; exact x, fun m o => by simp only [v o, y m o]⟩⟩
  choose φ s x y using fun i => key (pow_pos F.p_pos e) (h.modular i).1
  refine ((p.closed r).inter (Affine.closed_forall fun i => Affine.closed_eq (s i) (coord_mem i))).congr fun t _ => ⟨fun ⟨p, q⟩ ne => ?_, fun p => ?_⟩
  · obtain ⟨m, o, e⟩ := p (Function.ne_iff.1 fun z : (ρ · t) = 0 => ne (funext fun i => by rw [← q i, z, x]; rfl))
    exact ⟨m, o, funext fun i => by rw [← y i m o, funext e, q i]⟩
  obtain rfl | ne := eq_or_ne t 0
  · exact ⟨by simp [z], by simp only [Set.mem_ofPred_eq, z]; exact x⟩
  obtain ⟨m, o, rfl⟩ := p ne
  exact ⟨fun _ => ⟨m, o, fun l => (v o l).symm⟩, by simp [v o, y _ m o]⟩

theorem exists_marked {x : ι → k} (ne : x ≠ 0) (z : ∀ G : MvPolynomial ι k, (∀ m, G.eval (c · m) = 0) → G.eval x = 0) : ∃ m, (c · m) = x := by
  obtain ⟨S, s, p⟩ := h.exists_cones
  by_contra! n
  obtain ⟨φ, r, ne, v⟩ := Affine.closed_biUnion (fun B s => (p B s).1) x trivial (by simp [ne, n])
  obtain ⟨e, G, g⟩ := mem_space.1 r
  refine pow_ne_zero _ ne (g x ▸ z G fun m => ?_)
  obtain ⟨γ, i, B, s, o⟩ := s m.pair
  simp [g, v (c · m) trivial (Set.mem_biUnion s fun _ => ⟨γ • m, o, funext fun _ => (h.modular _).2 γ i m⟩)]

theorem exists_eval (l : 0 < d) (w : IsModular Γ (d * a) (d * b) f) : ∃ (e : ℕ) (G : MvPolynomial ι k), ∀ m, G.eval (c · m) = f m ^ F.p ^ e := by
  obtain ⟨S, s, p⟩ := h.exists_cones
  choose! φ r x y using fun B s => (p B s).2 d l f w.1
  have fac : f.FactorsThrough (flip c) := fun m m' e => by
    obtain ⟨γ, g, t⟩ := h.inj (congrFun e)
    obtain ⟨δ, i, B, s, o⟩ := s m'.pair
    have := y B s (δ • γ • m) (by simpa [t])
    have := y B s (δ • m') o
    simp only [(h.modular _).2 _ i, (h.modular _).2 _ g, w.2 _ i, w.2 _ g] at *
    exact ‹_ = f m›.symm.trans ((congrArg _ e).trans this)
  let C := Affine.closed_biUnion fun B s => (p B s).1
  obtain ⟨ψ, r, v⟩ : (flip c).extend f 0 ∈ C.sub.ring := by
    refine Affine.of_closed (I := S) (T := fun B => {x | x ≠ 0 → ∃ m, m.pair.LiesOnComponent₂ B ∧ (c · m) = x})
      (fun B s t _ n => ((p B s).1 t trivial n).imp fun _ q => ⟨C.le_sub q.1, q.2.1, fun t _ => q.2.2 t trivial⟩) (fun t m => by simpa using m.2)
      fun B s => ⟨_, C.le_sub (r B s), fun t _ u => ?_⟩
    obtain rfl | ne := eq_or_ne t 0
    · rw [Function.extend_apply' (f := flip c) f 0 0 fun ⟨m, e⟩ => let ⟨i, n, _⟩ := h.peak m; n (congrFun e i)]; exact x B s
    obtain ⟨m, o, rfl⟩ := u ne
    exact (y B s m o).trans (fac.extend_apply ..).symm
  obtain ⟨e, G, g⟩ := mem_space.1 r
  refine ⟨e, G, fun m => ?_⟩
  obtain ⟨γ, i, B, s, o⟩ := s m.pair
  rw [g, v _ trivial (Set.mem_biUnion s fun _ => ⟨γ • m, o, funext fun _ => (h.modular _).2 γ i m⟩), ← fac.extend_apply 0]; rfl

end Coordinates

end RamanujanBound.Pair
