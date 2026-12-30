import Gln.GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace RankTwoForms.Integers.Pascal.Units
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Lin.Sub Set
variable {n k : ℕ} {c : ℝ}

theorem isStep_value {α β γ α' β' γ' : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
    [Lattice γ] [BoundedOrder γ] [RankLattice γ] [Lattice α'] [BoundedOrder α'] [RankLattice α'] [Lattice β'] [BoundedOrder β'] [RankLattice β']
    [Lattice γ'] [BoundedOrder γ'] [RankLattice γ'] {P : Plane n α β γ} {Q : Plane n α' β' γ'} {G} (g : P.IsStep k G c) {f : γ → γ'}
    (mono : Monotone f) (r : ∀ a, rk (f a) = rk a) (A : ∀ s t, f (P.l (P.U.A s) ⊔ P.r (P.V.A t)) ≤ Q.l (Q.U.A s) ⊔ Q.r (Q.V.A t))
    (x : ∀ s t, f (P.l (P.U.x s) ⊔ P.r (P.V.x t)) ≤ Q.l (Q.U.x s) ⊔ Q.r (Q.V.x t))
    (m : ∀ s t, f (P.l (P.U.m s) ⊔ P.r (P.V.m t)) ≤ Q.l (Q.U.m s) ⊔ Q.r (Q.V.m t)) : Q.IsStep k (f G) c := by
  refine ⟨g.pos, g.fine, g.mem, fun {t} h => ?_⟩
  have key {y z : ℝ → γ} {y' z' : ℝ → γ'} (l : ∀ s t, f (y s ⊔ z t) ≤ y' s ⊔ z' t) : rk (G ⊓ stair n y z t) ≤ rk (f G ⊓ stair n y' z' t) := by
    rw [← r]; refine rk_mono ((mono.map_inf_le ..).trans (inf_le_inf_left _ (Finset.le_inf fun s h => le_inf ((mono (stair_le h)).trans (l ..)) ?_)))
    rw [stair_comm, sup_comm]; exact (mono ((stair_le h).trans (sup_comm ..).le)).trans (l ..)
  refine ⟨(g.fits h).low.trans (key A), le_trans ?_ (g.fits h).x, le_trans ?_ (g.fits h).m⟩ <;> rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, r]
  exacts [sub_le_sub_left (key x) _, sub_le_sub_left (key m) _]

variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {V : Rough L ι} {V' : Rough L κ} {S : Set Site}

abbrev steps (V : Rough L ι) (V' : Rough L κ) (t : ℝ) := [(V.A t, V'.A t), (V.x t, V'.x t), (V.m t, V'.m t)]

theorem exists_step (x : Point L Ω) (z : V.zero = ⊥) (z' : V'.zero = ⊥) (e : V.unit = 1) (e' : V'.unit = 1) (o : V.In (On S)) (o' : V'.In (On Sᶜ))
    (q : 0 < k) (h : V.Close (bandTolerance 2 k) V') (n : (V.map (x ·)).Near (bandTolerance 2 k)) (n' : (V'.map (x ·)).Near (bandTolerance 2 k)) (m : c ∈ Icc 0 1) :
    ∃ K, rk (x ((V.A 1).tens (V'.A c)) ⊓ x K) ≤ 68 / k ∧ rk (x ((V.A c).tens (V'.A 1)) ⊓ x K) ≤ 68 / k ∧
      ∀ t, ∀ Y ∈ steps V V' t, dist ((V.A 1 ⊓ Y.1).tens (V'.A c) ⊔ K) ((V.A c).tens (V'.A 1 ⊓ Y.2) ⊔ K) ≤ 2 * c ^ 2 + 184 / k := by
  have u : Cut S V 2 k := ⟨two_pos, q, o, h.left⟩; have v : Cut Sᶜ V' 2 k := ⟨two_pos, q, o', h.right⟩
  have u' : Cut S (V.map (x ·)) 2 k := ⟨two_pos, q, o.map fun _ => x.on, n⟩
  have v' : Cut Sᶜ (V'.map (x ·)) 2 k := ⟨two_pos, q, o'.map fun _ => x.on, n'⟩
  have c1 : c / 2 ≤ 1 := by linarith [m.2]
  have tc : 1 / 2 + c / 2 ≤ 1 := by linarith [m.2]
  have t1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have two (a : ℝ) : 2 * (a / 2) = a := by ring
  obtain ⟨G, g⟩ := h.exists_graph ⟨S, o, o'⟩; replace g := u.isStep v g ⟨by linarith [m.1], c1⟩; generalize u.ind v (G _) = G at g
  have null : V.null V' = ⊥ := by simp [Rough.null, z, z']
  have null' : (V.map (x ·)).null (V'.map (x ·)) = ⊥ := by simp [Rough.null, Rough.map, z, z']
  have tens (s t) := x.map_tens (On.indep_compl (o.2 s).1 (o'.2 t).1)
  let f (X : (u.prod v).Sub) : (u'.prod v').Sub :=
    ⟨x X.1, trivial, null'.trans_le bot_le, le_sup_of_le_left ((x.mono (X.4.trans (by simp [null]))).trans (tens 2 2).le)⟩
  have l (a : u.toRankedSubquotient.Sub) (b : v.toRankedSubquotient.Sub) (a' : u'.toRankedSubquotient.Sub) (b' : v'.toRankedSubquotient.Sub) (i : x a.1 ≤ a'.1) (j : x b.1 ≤ b'.1) :
      f ((u.plane v).l a ⊔ (u.plane v).r b) ≤ (u'.plane v').l a' ⊔ (u'.plane v').r b' := by
    change x (((u.plane v).l a).1 ⊔ ((u.plane v).r b).1) ≤ ((u'.plane v').l a').1 ⊔ ((u'.plane v').r b').1
    simp only [Cut.val_l, Cut.val_r, null, null', sup_bot_eq]
    grw [x.map_tens_sup_tens (On.indep_compl (o.2 2).1 b.2) (On.indep_compl a.2 (o'.2 2).1) (On.indep_compl a.2 b.2) a.4 b.4, i, j]; rfl
  have g' : (u'.plane v').IsStep k (f G) (c / 2) := isStep_value g (fun _ _ => x.mono)
    (fun a => by change (rk (x a.1) - rk (Rough.null _ _)) / _ = (rk a.1 - rk (Rough.null _ _)) / _; rw [null, null']; simp [Rough.map])
    (fun _ _ => l _ _ _ _ (x.inf_le ..) (x.inf_le ..)) (fun _ _ => l _ _ _ _ (x.inf_le ..) (x.inf_le ..)) fun _ _ => l _ _ _ _ (x.inf_le ..) (x.inf_le ..)
  have small {s t} (a : s / 2 ≤ 1) (b : t / 2 ≤ 1)
      (r : rk ((u'.plane v').l (u'.leg.A (s / 2)) ⊓ (u'.plane v').r (v'.leg.A (t / 2)) ⊓ f G) ≤ 17 * (k : ℝ)⁻¹) :
      rk (x ((V.A s).tens (V'.A t)) ⊓ x G.1) ≤ 68 / k := by
    rw [RankedSubquotient.rk_eq, RankedSubquotient.val_inf, Cut.val_l_r, u'.val_A' a, v'.val_A' b] at r
    simp only [null', two, sup_bot_eq, excess_bot₂] at r; simp only [Rough.map, e, e', f] at r
    rw [tens]; linear_combination 4 * r
  refine ⟨G.1, small t1 c1 (g'.rk_inf_le tc le_rfl), small c1 t1 (by rw [inf_comm ((u'.plane v').l _)]; exact g'.flip.rk_inf_le tc le_rfl), fun a Y m => ?_⟩
  have val (a b) : a.val.tens b.val ⊔ G.1 = ((u.plane v).l a ⊓ (u.plane v).r b ⊔ G).1 := by rw [RankedSubquotient.val_sup, Cut.val_l_r, null, sup_bot_eq]
  have ex (X Y : (u.prod v).Sub) : exc X.1 Y.1 = 2 ^ 2 * exc X Y := by simpa only [e, e', mul_one, div_one] using u.excess_val_div_unit v X Y
  have key {y y'} (l : dist ((u.plane v).l y ⊓ (u.plane v).r (v.leg.A (c / 2)) ⊔ G) ((u.plane v).l (u.leg.A (c / 2)) ⊓ (u.plane v).r y' ⊔ G) ≤
      2 * (c / 2) ^ 2 + 46 * (k : ℝ)⁻¹) : dist (y.1.tens (v.leg.A (c / 2)).1 ⊔ G.1) ((u.leg.A (c / 2)).1.tens y'.1 ⊔ G.1) ≤ 2 * c ^ 2 + 184 / k := by
    rw [val, val, dist_eq_excess_add_excess, ex, ex]; rw [dist_eq_excess_add_excess] at l; linear_combination 4 * l
  have k₀ := key (g.dist_step (t := min (1 / 2) (a / 2)) (by grw [min_le_left, tc]) 0)
  have k₁ := key (g.dist_step tc (a / 2)); have k₂ := key (g.swap.dist_step tc (a / 2))
  rw [u.val_A' c1, v.val_A' c1] at k₀ k₁ k₂
  simp only [Cut.plane_U, Cut.plane_V, Leg.x_zero, inf_top_eq, u.leg.mono.map_inf, v.leg.mono.map_inf, RankedSubquotient.val_inf, u.val_A' t1, v.val_A' t1,
    Cut.val_x, Cut.val_m, u.val_A (a / 2), v.val_A (a / 2), two, ← inf_assoc, inf_eq_left.2 (h.left.mono one_le_two),
    inf_eq_left.2 (h.right.mono one_le_two)] at k₀ k₁ k₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> assumption

end RankTwoForms.Integers.Pascal.Units
