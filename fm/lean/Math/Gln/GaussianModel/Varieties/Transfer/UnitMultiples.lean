import Gln.GaussianModel.Varieties.Transfer.Generic
import Gln.GaussianModel.Varieties.Transfer.DefectBound
noncomputable section
namespace GaussianVarieties.Transfer
open Filter Topology Contract GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)
open Fintype (card)
attribute [local irreducible] mrank rdim Problem.sol
variable {F R J α : Type} [Fintype J] [Fintype α] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} (γ : Germs F R)
  {W : Problem S F α} {r d : S.ι → ℕ} {a : S.ι → ℝ}

theorem limit_finite {f x} (fin : W.Finite) (h : Tendsto (fun i => γ.scaled f (W.map (γ.lift · i)) i) γ.filter (𝓝 x)) : γ.limit f W = x :=
  (tendsto_const_nhds.congr' ((Problem.eventually_subset_part fin .rfl).mono fun s e => by
    rw [← (W.part_subset s).antisymm e] at h; exact h.limUnder_eq.symm)).limUnder_eq

def stretch (r : S.ι → ℕ) (m : S.Mark) : S.Mark := fun k => (m k).map fun p => (p.1, r k * p.2)

theorem ideal_stretch (m : S.Mark) (k u) : (stretch r m k).ideal u = (m k).ideal (r k * u) := Ideal.ext fun _ => by
  simp [Factor.Mark.mem_ideal, stretch, Factor.Mark.product, Function.comp_def, mul_comm (r k : ℝ), mul_assoc]

theorem size_stretch (m : J → S.Mark) (f : J → α → R) (u) : Problem.size (fun k => d k * r k) (.range fun j => (stretch r (m j), f j)) u =
    rdim R (Problem.sol (.range fun j => (m j, f j)) (r * u) fun k => d k * (r * u) k) := congrArg (fun V : Submodule .. => rdim R V) <| Submodule.ext fun _ => by
  simp only [Problem.mem_sol, Set.forall_mem_range, Blocks.Mark.ideal, ideal_stretch, Pi.mul_apply, ← Nat.cast_mul, Int.ceil_natCast, mul_assoc]

theorem dimAt_eq (m : J → S.Mark) (f : J → α → F) :
    γ.dimAt r (.range fun j => (m j, f j)) d = γ.dim (.range fun j => (stretch r (m j), f j)) (fun k => d k * r k) / S.vol (r ·) :=
  congrArg (· / _) (limit_finite γ (Set.finite_range _) ((γ.tendsto_dim _ f _ (fun _ _ => γ.mk_lift _) _).congr fun i => by
    rw [Problem.map_range, Germs.scaled, size_stretch]))

theorem ceil_mul (d u : ℕ) : ⌈(d * u : ℝ)⌉ = d * u := by exact_mod_cast Int.ceil_natCast (R := ℝ) (d * u)

theorem dimAt_one : γ.dimAt 1 W d = γ.dim W (d ·) := by
  rw [Germs.dimAt, Germs.dim, show S.vol ((1 : S.ι → ℕ) ·) = 1 by simp [Blocks.vol], div_one]
  exact congrArg (γ.limit · W) (funext₂ fun W u => congrArg₂ (fun u g => rdim R (W.sol u g)) (one_mul u) (by simp [ceil_mul]))

theorem homology_dimAt [DecidableEq α] {b} (h : S.Divides b) (le : ∀ k, b ≤ d k) (pos : ∀ k, 0 < r k) (m : J → S.Mark) (f : J → α → F) :
    γ.limit (fun W u => W.homology (r * u) fun k => d k * (r * u) k) (.range fun j => (m j, f j)) / S.vol (r ·) =
      2 * γ.dimAt r (.range fun j => (cycleMarks α m j, cycleCoefs f j)) (d · + (S.width + 1)) - ∑ T : Face S, γ.dimAt r (.range fun j => (m j, f j)) (d · + T.card) := by
  simp only [dimAt_eq, ← Finset.sum_div, ← mul_div_assoc, ← sub_div]
  refine congrArg (· / _) (limit_finite γ (Set.finite_range _) ((((γ.tendsto_dim _ _ (cycleCoefs (γ.lift <| f · ·)) (by simp [map_cycleCoefs]) _).const_mul 2).sub
    (tendsto_finsetSum _ fun T _ => γ.tendsto_dim _ f _ (fun _ _ => γ.mk_lift _) _)).congr fun i => ?_))
  simp only [Germs.scaled, size_stretch, Problem.map_range]
  rw [homology_eq (u := r * S.units (γ.n i)) h (fun k => Nat.mul_pos (pos k) (S.units_pos (γ.pos i) k)) fun k => by gcongr; exact le k, sub_div, Finset.sum_div, mul_div_assoc,
    show cycleCoefs (S := S) (fun j p => γ.lift (f j p) i) = fun j p => cycleCoefs (γ.lift <| f · ·) j p i from
      (funext₂ (map_cycleCoefs (Pi.evalRingHom (fun _ => R) i) (γ.lift <| f · ·))).symm]
  refine congrArg₂ _ (congrArg (fun x => 2 * (x / _)) ?_) (Finset.sum_congr rfl fun T _ => congrArg (· / _) ?_) <;>
    exact congrArg (fun g => rdim R (Problem.sol _ _ g)) (funext fun _ => by push_cast; ring)

theorem dim_zero [DecidableEq α] (pos : ∀ k, 0 < r k) : γ.dim (.range fun j : α => (stretch r .zero, fun p => if p = j then 1 else 0)) a = 0 :=
  tendsto_nhds_unique (γ.tendsto_dim _ _ (fun j p => if p = j then 1 else 0) (by simp) a) <| tendsto_const_nhds.congr fun i => by
    rw [Germs.scaled, Problem.size, (Submodule.eq_bot_iff (Problem.sol ..)).2 fun s m => funext fun j => ?_]
    · simp
    have := (Problem.mem_sol.1 m).2 _ ⟨j, rfl⟩
    rw [Fintype.sum_eq_single j (by simp +contextual)] at this
    have e (u) : (stretch r .zero).ideal u = Blocks.Mark.zero.ideal fun k => r k * u k := by simp only [Blocks.Mark.ideal, ideal_stretch]
    simpa [e, Blocks.Mark.map_zero fun k => Nat.mul_pos (pos k) (S.units_pos (γ.pos i) k), ← Algebra.TensorProduct.one_def] using this

theorem ideal_conj {X : Factor} {m m' : X.Mark} (σ : Qbar →+* Qbar) (e : m' = m.map fun p => (MvPolynomial.map σ '' p.1, p.2)) (u : ℕ) :
    m'.ideal u = (exps m fun t => ⌈(m.get t).2 * u⌉₊).map (MvPolynomial.map σ) := by
  subst e; rw [mark_eq (m := m) σ (by simp) (by simp)]; simp

theorem stageRank_int {L β : Type} [Fintype L] [DecidableEq L] [Fintype β] (w) (A : Formula (L × Qbar × ℝ) α β) : stageRank (R := R) w (A.map (Sum.map id Int.cast)) = plainRank Qbar w A := by
  rw [stageRank, plainRank, ← mrank_scalar (algebraMap Qbar R), Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 2; ext p q
  cases h : A p.1 q.1 <;> simp [subst, h, ← Matrix.diagonal_intCast, Matrix.diagonal_apply, apply_ite (algebraMap Qbar R)]

theorem Steady.tendsto_size (steady : Steady) (mov : ∀ k, S.moving k) (pos : ∀ k, 0 < a k) (m : J → S.Mark) :
    Tendsto (fun n : ℕ => Problem.size a (.range fun j => (m j, fun _ : α => (1 : R))) (S.units n) / S.vol (S.units n)) atTop (𝓝 (γ.dim (.range fun j => (m j, fun _ : α => 1)) a)) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ((tendsto_iff_ultrafilter ..).2 fun l le => ?_)
  let γ' : Germs (UltraPower R l) R := ⟨l, (· + 1), Nat.succ_pos, (tendsto_add_atTop_nat 1).mono_left le, .id _ _, toUltraPower Qbar R l, rfl⟩
  refine (γ'.tendsto_dim m (fun _ (_ : α) => 1) (fun _ _ => 1) (by simp) a).trans_eq (congrArg _ (eq_of_forall_dist_le fun ε hε => ?_))
  obtain ⟨E, est⟩ := exists_estimate (m := m) (fun _ _ => good_field) (fun _ _ => over_bar _) (fun k _ => pos k) (half_pos hε)
  obtain ⟨U, x⟩ := reads_one (m := m) γ E.b_pos (fun k _ => pos k) fun _ (_ : α) => 1
  obtain ⟨V, y⟩ := reads_one (m := m) γ' E.b_pos (fun k _ => pos k) fun _ (_ : α) => 1
  have key {F : Type} [OpField F] [Algebra Qbar F] {γ : Germs F R} (U : Limit R (Leg S) γ.filter fun i => ⌈1 * E.b * γ.n i⌉₊) {α β : Type} [Fintype α] [Fintype β] (A : Formula _ α β) :
      mrank (A.map (Sum.elim U.x (Int.castRingHom _))) = (steady A).choose :=
    tendsto_nhds_unique (by simpa [stageRank_int] using! U.tendsto A Int.cast)
      ((steady A).choose_spec.comp (tendsto_nat_ceil_atTop.comp ((tendsto_n γ).const_mul_atTop (mul_pos one_pos E.b_pos))))
  have same := E.value_congr (fun A => (key U A).trans (key V A).symm) (fun _ => 1) fun _ (_ : α) => 1
  have vol := tendsto_nhds_unique ((course m a γ (.id _) one_pos).sections γ' fun k _ => pos k) (Course.sections γ _ fun k _ => pos k)
  replace x := est x; replace y := est y
  simp only [Estimate.value, E.p_eq mov, map_one, vol, eq_intCast, Int.cast_one] at x y same
  exact (by clear * -; grind : ∀ {a b c d e : ℝ}, |a - b - c| ≤ ε / 2 → |a - d - e| ≤ ε / 2 → c = e → |d - b| ≤ ε) x y same

theorem Steady.ordinary {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] (steady : Steady) (v : Place A) {side : S.ι → Bool} {s : Set S.Mark}
    (mov : ∀ k, S.moving k) (fin : s.Finite) (pos : ∀ k, 0 < d k) : letI u i k := v.scale side k * v.N i
    Tendsto (fun i => rdim R (Problem.sol ((·, fun _ : Unit => (1 : R)) '' s) (u i) fun k => d k * u i k) / S.vol (u i ·)) v.filter
      (𝓝 (γ.dimAt (v.scale side) ((·, fun _ : Unit => 1) '' s) d)) := by
  obtain ⟨n, m, rfl⟩ := fin.fin_embedding
  rw [← Set.range_comp, ← Set.range_comp, Function.comp_def, Function.comp_def, dimAt_eq]
  refine (((steady.tendsto_size γ mov (fun k => mod_cast Nat.mul_pos (pos k) (by unfold Place.scale; split_ifs <;> simp)) _).comp (tendsto_atTop.2 fun n =>
    (v.dvd _ n.succ_pos).mono fun i h => n.le_succ.trans (Nat.le_of_dvd (v.pos i) h))).div_const _).congr fun i => ?_
  rw [Function.comp, size_stretch, div_div, show S.units (v.N i) = fun _ => v.N i from funext fun k => ite_eq_left (mov k)]
  exact congrArg _ (by simp [Blocks.vol, Blocks.units, mov, mul_pow, Finset.prod_mul_distrib, mul_comm])

variable {A E T : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A] [Ring E] [Algebra Qbar E] {l : Ultrafilter T} {G : T → Local A}
  {Λ : T → Type} [∀ t, Ring (Λ t)] [∀ t, RamanujanBound.BigLength (Λ t)] {Q M : ∀ t, (G t).Value (Λ t)} {N : ∀ t, Submodule (Λ t) (Q t)}

variable (N M) in
structure Family (U : ∀ t, (G t).I → S.ι → ℕ) (σ : T → S.ι → Qbar →+* Qbar) (top : ∀ t, (S.ι → ℕ) → Submodule (Λ t) (M t)) (mark : ∀ t, S.Mark → Submodule (Λ t) (M t)) : Prop where
  zero (t) : mark t .zero = ⊥
  out : ∃ (𝔣 : ∀ t, (G t).Frame) (_ : ∀ t, (G t).Has (𝔣 t)), (∀ t i, card ((𝔣 t).w i) = S.vol (U t i ·)) ∧
    ∀ {J : Type} [Fintype J] (m : J → S.Mark) (d) (B : Subalgebra A Qbar) [Module.Finite A B], ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β), ∀ t,
      (∀ i k, ∃ (c : ℕ) (q : J → Matrix (Fin c) _ B), Presents B.val.toRingHom (degrees _ ((d k : ℕ) * U t i k)) (fun j => ((m j).turn (σ t) k).ideal (U t i k)) q) →
        Covers β B (𝔣 t) (fun i k => d k * U t i k) (fun i k j => ((m j).turn (σ t) k).ideal (U t i k)) (Q t) (M t) (N t) ⊥ (top t d) (mark t <| m ·)

theorem whole_topAt (X : RamanujanBound.Variety A) [Embedded X S] {G : Local A} (L : Layout S G) {Λ : Type} [Ring Λ] {Q : G.Value Λ} {N} (h : Q.Whole N) (d) : (L.sec X Q).Whole (topAt X L Q N d) :=
  h.sub.inf Local.Value.whole_part

theorem family (X : RamanujanBound.Variety A) [Embedded X S] [Jets.Base X] (L : ∀ t, Layout S (G t)) (h : ∀ t, (Q t).Whole (N t)) :
    Family (fun t => ((L t).sec X (Q t)).toValue) N (L · |>.u) (L · |>.conj) (fun t => topAt X (L t) (Q t) (N t)) fun t => (L t).mark X (Q t) ⊥ :=
  ⟨fun _ => Layout.mark_bot, _, fun t => (L t).has, fun t => (L t).card, fun {J} _ m d B _ => (exists_covers (J := J) B X d).elim fun _ k =>
    ⟨_, _, inferInstance, fun t => k (L t) m (h t) fun _ => Local.Value.whole_bot⟩⟩

theorem family₂ {S' : Blocks} (X Y : RamanujanBound.Variety A) [Embedded X S] [Jets.Base X] [Embedded Y S'] [Jets.Base Y] (L : ∀ t, Layout S (G t)) (K : ∀ t, Layout S' (G t))
    (h : ∀ t, (Q t).Whole (N t)) : Family (S := S.prod S') (fun t => ((L t).sec₂ X (Q t) (K t) Y).toValue) N (fun t i => Sum.elim ((L t).u i) ((K t).u i))
      (fun t => Sum.elim (L t).conj (K t).conj) (fun t d => topAt Y (K t) ((L t).sec X (Q t)).toValue (topAt X (L t) (Q t) (N t) (d <| .inl ·)) (d <| .inr ·))
      fun t m => (K t).mark Y ((L t).sec X (Q t)).toValue ((L t).mark X (Q t) ⊥ (m <| .inl ·)) (m <| .inr ·) := by
  refine ⟨fun t => (congrArg ((K t).mark Y ((L t).sec X (Q t)).toValue · .zero) Layout.mark_bot).trans Layout.mark_bot, fun t => (L t).frame.mul (K t).frame, inferInstance,
    fun t i => by rw [Blocks.vol_prod, Fintype.card_prod, Nat.cast_mul, (L t).card, (K t).card]; rfl, fun {J} _ m d B _ => ?_⟩
  obtain ⟨n, a⟩ := exists_covers (J := J) B X (d <| .inl ·)
  obtain ⟨n', b⟩ := exists_covers (J := J) B Y (d <| .inr ·)
  exact ⟨Fin (n + 1) × Fin (n' + 1), _, inferInstance, fun t p => .prod (a (L t) (fun j k => m j (.inl k)) (h t) (fun _ => Local.Value.whole_bot) fun i k => p i (.inl k))
    (b (K t) (fun j k => m j (.inr k)) (whole_topAt X _ (h t) _) (fun _ => Layout.whole_mark Local.Value.whole_bot _) fun i k => p i (.inr k))⟩

variable [∀ t, FinLen (Λ t) (N t)] {U : ∀ t, (G t).I → S.ι → ℕ} {conj : T → S.ι → Qbar →+* Qbar} {top : ∀ t, (S.ι → ℕ) → Submodule (Λ t) (M t)}
  {mark : ∀ t, S.Mark → Submodule (Λ t) (M t)}

theorem Family.finLen (h : Family M N U conj top mark) (t d) : FinLen (Λ t) (top t d) ∧ (rlen (Λ t) (N t) = 0 → rlen (Λ t) (top t d) = 0) := by
  obtain ⟨_, _, -, h⟩ := h.out
  obtain ⟨_, _, _, h⟩ := h (J := Empty) nofun d ⊥
  exact (h t fun _ _ => ⟨0, 0, 0, by simp⟩).finLen.imp_right fun l z => (l.trans (by simp [z])).antisymm ENNReal.toReal_nonneg

variable {γ}

theorem Sight.Generic.tendsto_sol {V : Sight l Q N} {φ : E →+* V.carrier} {ε u σ} (h : V.Generic γ φ ε u σ) (steady : Steady) (good : ∀ k, GoodOver A (S.factor k))
    (fam : Family M N U conj top mark) (side : S.ι → Bool) (τ : S.ι → Qbar →+* Qbar) (hr : ∀ k, 0 < r k) (hd : ∀ k, 0 < d k) (hU : ∀ t i k, U t i k = r k * S.units (u (side k) t i) k)
    (hσ : ∀ t k, conj t k = (if S.moving k then σ (side k) t else .id _).comp (τ k)) (m : J → S.Mark) {f : J → α → E} {f' : ∀ t, J → α → (G t).Coef}
    (hf : ∀ j, V.Lifts φ (f' · j) (f j)) : Tendsto (fun t => rlen (Λ t) ((M t).sol (mark t) (.range fun j => (m j, f' t j)) (top t d)) / rlen (Λ t) (N t)) l
      (𝓝 (γ.dimAt r (.range fun j => ((m j).turn τ, (ε <| f j ·))) d)) := by
  classical
  obtain ⟨𝔣, _, size, cover⟩ := fam.out
  have vol := S.vol_pos (u := (r ·)) (mod_cast hr)
  have key {J : Type} [Fintype J] (m : J → S.Mark) {f : J → α → E} {f' : ∀ t, J → α → (G t).Coef} (hf : ∀ j, V.Lifts φ (f' · j) (f j)) :=
    h.tendsto_codim (m := fun j => stretch r ((m j).turn τ)) (a := fun k => d k * r k) steady good side (fun k => mod_cast Nat.mul_pos (hd k) (hr k)) vol
      (fun t i => by simp [size, hU, Blocks.vol, mul_pow, Finset.prod_mul_distrib])
      (fun t i k => by simp only [hU, ← Blocks.cast_units (N := ℝ), ← Nat.cast_mul, Int.ceil_natCast, mul_assoc]) (fun t i k j => by
        rw [hU, ← ideal_stretch, ← Blocks.cast_units]
        exact ideal_conj _ (by simp [stretch, Blocks.Mark.turn, hσ, Set.image_image, MvPolynomial.map_map]) _) (cover m d) hf
  have all := key (fun _ : α => .zero) (f := fun j p => if p = j then 1 else 0) (f' := fun _ j p => if p = j then 1 else 0) fun j =>
    ⟨1, ⟨1, map_one V.ψ⟩, fun p => by dsimp only; split_ifs <;> simp [← Pi.one_def, ← Pi.zero_def]⟩
  rw [show (Set.range fun j : α => (stretch r (Blocks.Mark.zero.turn τ), fun p => ε (if p = j then 1 else 0))) =
    .range fun j => (stretch r .zero, fun p => if p = j then 1 else 0) by
    congr! <;> simp [funext_iff, stretch, Blocks.Mark.turn, Blocks.Mark.zero], dim_zero γ hr] at all
  rw [dimAt_eq]
  convert (all.sub (key m hf)).div_const (S.vol (r ·)) using 2 with t
  · have a : (M t).sol (fun _ : α => mark t .zero) (.range fun j => (j, fun p => if p = j then 1 else 0)) (top t d) = ⊥ := eq_bot_iff.2 fun s m => funext fun j => by
      have := (Local.Value.mem_sol.1 m).2 _ ⟨j, rfl⟩
      rw [Local.Value.form_apply, Fintype.sum_eq_single j (by simp +contextual)] at this; simpa [fam.zero] using this
    have b : (M t).sol (mark t <| m ·) (.range fun j => (j, f' t j)) (top t d) = (M t).sol (mark t) (.range fun j => (m j, f' t j)) (top t d) := by
      ext; simp only [Local.Value.mem_sol, Set.forall_mem_range]
    rw [a, b, show rlen (Λ t) (⊥ : Submodule (Λ t) (α → M t)) = 0 by simp [rlen], eq_div_iff vol.ne']; ring
  · ring

end GaussianVarieties.Transfer
