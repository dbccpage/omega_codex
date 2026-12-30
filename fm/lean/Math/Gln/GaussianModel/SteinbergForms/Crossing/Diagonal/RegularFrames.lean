import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.PackedFrames

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg hodge)
open Lifting (Piece Nets)
open Lifting.Degrees (Grid)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {H D : Filling.Divisor n} {a b : Y.Pt → Bop K} {U S : Set Site}
  {Z : Y.Pt → Bool} (A : Gauge Y Z S) {m : K.Sub Unit} {θ : ℝ}
set_option linter.unusedSectionVars false

@[simp] theorem height_std (w) : Y.gauss.height (std n w) = 0 := by
  rw [Divisor.std_apply, map_sum]; exact sum_eq_zero fun k _ => by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

theorem homology_frames (z : 0 ≤ deg D) (θ) (a : Fin 2 → ℕ) (k : Fin 2) : ((A.frames D).lattice.cut θ).mod.homology (fun j => a + Pi.single k j) (A.A.x k) = 0 := by
  let H (j : ℕ) := D + hodge n (a + Pi.single k j)
  let e (I : Finset (Fin n)) := A.A.grid.mono (∑ i ∈ I, Pi.single k (Pi.single i 1))
  let W (I : Finset (Fin n)) := Divisor.powers (.coord k) (fun _ => 1) Iᶜ
  have pos (I) : 0 ≤ W I := Divisor.powers_nonneg (fun _ => zero_le_one) _
  have gap (I) : ∑ i ∈ Iᶜ, (Poles.axis k i).gap = H n - W I - H #I := by
    rw [← map_sum, Poles.gap_apply, show (∑ i ∈ Iᶜ, Poles.axis k i).div = W I by simp [W, Divisor.powers], sub_right_comm]
    simp only [H, add_sub_add_left_eq_sub, hodge, ← map_sub]; congr 2; funext j
    by_cases h : j = k <;> simp [W, Divisor.powers, h, card_compl, Nat.cast_sub (card_finset_fin_le I)]
  have m (I : Finset (Fin n)) : ∃ u : Y.Germˣ, u = A.φ (e I) ∧ u.1 ∈ Y.sec S (∑ i ∈ I, (Poles.axis k i).gap) ∧ u⁻¹.1 ∈ Y.sec S (-∑ i ∈ I, (Poles.axis k i).gap) := by
    induction I using cons_induction with
    | empty => exact ⟨1, by simp [e], by simpa using A.mem A.A.one_mem⟩
    | cons i I _ h =>
      obtain ⟨u, a, b, c⟩ := A.unit k i; obtain ⟨v, x, y, z⟩ := h
      simp only [e, sum_cons, Grid.mono_add, map_mul, neg_add_rev]
      exact ⟨u * v, by simp [a, x, e], Y.mul_mem_sec b y, Y.mul_mem_sec z c⟩
  choose v eq m m' using fun I => gap I ▸ m Iᶜ
  choose u i o r using m
  choose w j p t using m'
  have inv (I) : Y.Inverse _ (u I) (w I) := ⟨i I, j I, Filter.Germ.coe_eq.1 (by simp [r, t])⟩
  have acts (I) : Y.Acts (H #I) (H n - W I) (u I) := ⟨(i I).1, (o I).mono A.le⟩
  have one (I) : Y.Acts (H n - W I) (H n) 1 := .one (sub_le_self _ (pos I))
  have acts' (I) : Y.Acts (H #I) (H n) (u I) := one_mul (u I) ▸ (one I).mul (acts I)
  have deg (I) : deg (H #I) = deg (H n - W I) := (sub_eq_zero.1 (by rw [← map_sub, ← gap, ← map_sum, Poles.deg_gap])).symm
  have image (I) : (Y.act (H #I) (H n) (u I)).act (Y.gauss.lattice (H #I)) = Y.gauss.lattice (H n) ⊓ sub (Y.part (H n) (W I)) := by
    rw [Y.gauss.lattice_inf_part (pos I) (sub_add_cancel ..), Y.height_powers, neg_zero, twist_zero,
      ← (inv I).act_lattice Y.gauss (deg I) (acts I).2 ((p I).mono A.le), ← act_comp, ← (one I).act_mul (acts I), one_mul]
  refine (A.frames D).lattice.homology_of_cech (A.A.isChain a k) (fun I => AddMonoidHom.mk' (Y.app (H #I) (H n) (u I)) (map_add _)) (fun I z m h => ?_) (fun I x m z => ?_) (fun ω m c => ?_) θ
  · have a := congr(rk (span $(image I)))
    rw [span_act, Hom.map_inf, Y.gauss.span_lattice, Y.gauss.span_lattice, span_sub, inf_eq_right.2 (Y.part_le _ (pos I)), Frames.part, ← (one I).image_frame,
      Y.gauss.rk_image_one (sub_le_self _ (pos I)) le_rfl, Y.rk_frame, ← Divisor.volume_congr (deg I), ← Y.rk_frame] at a
    have b : Y.frame (H #I) ⊓ (Y.act (H #I) (H n) (u I)).ker = ⊥ := by simpa [a] using (Y.act (H #I) (H n) (u I)).rk_exact (Y.frame (H #I))
    rw [← sub_eq_bot, Hom.map_inf, ← preact_sub, Lax.map_bot] at b
    exact Lin.Sub.mem_bot.1 (b.le ⟨m.1, (mem_preact _).2 (Lin.Sub.mem_bot.2 h)⟩)
  · obtain ⟨f, s, -, q⟩ := A.exists_form ((A.A.isChain a k).erase m)
    obtain ⟨-, h, q⟩ := q D
    have := Y.gauss.act_congr ((acts' I).mul h) (acts' (I.erase x)) <| Filter.Germ.coe_eq.1 <| by
      rw [Filter.Germ.coe_mul, r, r, s, eq, eq, compl_erase, ← map_mul, ← A.A.x_comm]
      simp [e, m, Grid.mono_add]
    erw [q]; simp [Frames.app, ← this, (acts' I).act_mul h, H]
  obtain ⟨η, a, b⟩ := Y.graded.exists_cech (D := H n) (k := k) (e := fun _ => 1) (fun _ => rfl) (fun _ => zero_le_one) (by simpa [H, hodge, ← add_assoc] using add_nonneg (z k) (a k).cast_nonneg)
    (fun I => (image I).le ((mem_act _).2 ⟨ω I, (Y.gauss_lattice _).ge (m I), rfl⟩)) c
  choose y a s using fun I => (mem_act _).1 ((image I).ge (a I))
  exact ⟨y, fun I => (Y.gauss_lattice _).le (a I), (congrArg _ (funext s)).trans b⟩

@[simp] theorem onMap_perm_one {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) : (perm 1).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph]; simp [-Hom.map_graph])

theorem koszul_move (π) (x : Fin n → SideOperator K) (X) : koszul θ ((perm π).onMap <| x ·) (move π <| X ·) = koszul θ x X := by
  have : kos ((perm π).onMap <| x ·) = (perm π).onMap (kos x) := by
    simp only [kos, Lifting.onMap_blockMap, Hom.onMap_sum, apply_ite (perm π).onMap, Hom.onMap_zsmul, Hom.onMap_zero]
  simp only [koszul, Diagonal.hom, size, this, ← Lifting.hom_sigma, ← move_act, ← move_twist]
  rw [len_move, len_move]

namespace End
variable (E : End Y H) (sub : E.home ∪ E.spare ⊆ S)

theorem op_congr (h : a ∈ E.ring) (k : b ∈ E.ring) (e : (a : Y.Germ) = b) : E.op a = E.op b := by
  have m := sub_mem h k
  have : Y.gauss.value (a - b) = 0 := Bop.rank_eq_zero.1 <| (Y.gauss.rank_value m.1.choose_spec (off m)).trans <|
    (Y.gauss.rank_congr (b := 0) (Germ.coe_eq.1 (by simp [e]))).trans (by simp [Frames.List.rank])
  rw [← sub_add_cancel a b, op_add m k, op, this]; simp

include sub in
theorem exists_action : ∃ ρ : A.A.B →+* SideOperator K, ∀ s, ∃ f ∈ E.ring, Off S f ∧ ↑f = A.φ s ∧ ρ s = E.op f := by
  choose f m e using A.germ
  replace e (s) : (f s : Y.Germ) = A.φ s := e s
  have k (s) : f s ∈ E.ring := ⟨(m s).1, Off.mono (m s).2 sub⟩
  exact ⟨.mk' ⟨⟨(E.op <| f ·), (E.op_congr (k _) (one_mem _) (by simp [e])).trans op_one⟩,
    fun s t => (E.op_congr (k _) (mul_mem (k s) (k t)) (by simp [e])).trans (op_mul (k s) (k t))⟩
    fun s t => (E.op_congr (k _) (add_mem (k s) (k t)) (by simp [e])).trans (op_add (k s) (k t)), fun s => ⟨_, k s, (m s).2, e s, rfl⟩⟩

def action : A.A.B →+* SideOperator K := (E.exists_action A sub).choose

theorem action_eq {s} (h : a ∈ E.ring) (e : ↑a = A.φ s) : E.action A sub s = E.op a :=
  let ⟨_, m, _, f, g⟩ := (E.exists_action A sub).choose_spec s; g.trans (E.op_congr m h (f.trans e.symm))

theorem exists_op (s) : ∃ f ∈ E.ring, Off S f ∧ ↑f = A.φ s ∧ E.action A sub s = E.op f := (E.exists_action A sub).choose_spec s

theorem on_action (s) : (On (E.own ∪ Sᶜ)).HasMap (E.action A sub s) := let ⟨_, m, o, _, g⟩ := E.exists_op A sub s; g ▸ on_op m o

theorem exists_form {s d} (h : s ∈ A.A.sec d) : ∃ f ∈ E.ring, Off S f ∧ Y.Integral (hodge n d) f ∧ E.action A sub s = E.op f :=
  let ⟨f, i, o, e⟩ := A.mem h; have m : f ∈ E.ring := ⟨⟨_, i.1⟩, o.mono sub⟩; ⟨f, m, o, i, E.action_eq A sub m e⟩

theorem action_emb {s a b} (h : s ∈ A.A.hom a b) (D) :
    (perm E.π).onMap ((E.emb _).comp ((A.rep D).act a b s)) = (E.action A sub s).comp ((perm E.π).onMap (E.emb _)) := by
  obtain ⟨f, e, o, k⟩ := A.exists_form h
  have m : f ∈ E.ring := ⟨⟨_, (k D).1.1⟩, o.mono sub⟩
  rw [E.action_eq A sub m e, (k D).2.2, E.emb_act m (k D).2.1, Hom.onMap_comp, op]

theorem action_small (ι : Type) [Finite ι] (M : K.Mod ι) : (Reduction.ValuationRanks.Valuations.diag ι (E.action A sub A.parts.ϖ)).act M ≤ twist A.δ M := by
  obtain ⟨c, o, e, h⟩ := A.scalar
  rw [E.action_eq A sub ⟨⟨_, Y.const_mem c⟩, fun _ => On.mono o bot_le⟩ e.symm, op, Y.gauss.value_const (On.mono o bot_le)]
  exact (o.fixed (g := E.π) (by simp) ▸ h ι M :)

include sub in
theorem image_le (u : U ⊆ S) : ⇑E.π⁻¹ '' U ⊆ S := by
  rintro _ ⟨t, h, e⟩; by_contra x; exact x (u (by rwa [← E.fix _ (x <| sub <| .inl ·), ← e, Equiv.Perm.inv_def, Equiv.apply_symm_apply]))

set_option maxHeartbeats 500000 in
theorem koszul_le (c : E.Const U m) (u : U ⊆ S) (p : 0 ≤ θ) (z : 0 ≤ deg D) (flat : Y.gauss.height D = 0) (k : ℕ) [NeZero k] (a : Fin 2 → ℕ) (i)
    (le : ∀ j ≤ n, deg (D + hodge n (a + k • Pi.single i j)) ≤ deg H) :
    koszul θ (E.action A sub <| A.A.x i · ^ k) (fun I => E.M m (D + hodge n (a + k • Pi.single i #I))) ≤ 0 := by
  have chain := (A.A.isNet_pow k i).toIsChain
  replace chain : A.A.degrees.IsChain (a + k • Pi.single i ·) (A.A.x i · ^ k) := ⟨fun j l => by simpa only [add_comm a] using A.A.grid.hom_le a (chain.mem j l), chain.comm⟩
  have stable {E : End Y H} {U m} (c : E.Const U m) (u : U ⊆ S) (sub) := stable_plain (ρ := E.action A sub) (X := (E.M m <| D + hodge n ·)) fun d s h a => by
    obtain ⟨f, m, o, i, e⟩ := E.exists_form A sub h
    exact e ▸ c.act_M m (o.mono u) i (height_std _) (op_R m i.1 (by rw [Divisor.hodge_plus, add_assoc]))
  wlog one : E.π = 1 generalizing E U m
  · let F : End Y H := { E with π := 1, fix := by simp }
    have c' : F.Const (⇑E.π⁻¹ '' U) (perm E.π⁻¹ m) :=
      ⟨On.image c.1 _, (Set.disjoint_image_iff E.π.injective).1 (by rw [Set.image_union, E.image_eq E.disjoint]; simpa [Set.image_image, F] using c.2)⟩
    have u' := E.image_le sub u
    refine le_of_eq_of_le ?_ (this F sub c' u' rfl)
    rw [← koszul_move E.π (F.action A sub <| A.A.x i · ^ k)]
    refine congrArg₂ _ (funext fun j => ?_) (funext fun I => ?_)
    · obtain ⟨f, m, -, e, q⟩ := E.exists_op A sub (A.A.x i j ^ k)
      rw [q, F.action_eq A sub m e]; exact congrArg _ (onMap_perm_one _).symm
    rw [move_lat, Hom.map_inf]; exact congrArg lat (congrArg₂ _ (congrArg (perm E.π ·) (show E.pack.image _ = perm 1 (E.pack.image (Sections.secs _ H Y)) by generalize E.pack.image _ = X; simp)) (by simp))
  have o : On (Y.sites ∪ Sᶜ ∪ E.spare)ᶜ m := On.mono c.1 (by have := c.2; simp [sites, own, one] at this; grind)
  have q : On (Y.sites ∪ Sᶜ)ᶜ (E.Q ⊓ m) := (On _).inf (On.mono E.on_Q (fun _ h => (·.elim (E.sites_subset_compl_spare · h) (· (sub (.inr h)))))) (On.mono o (by grind))
  have lies {a b s} (h : s ∈ A.A.hom a b) : On (Y.sites ∪ Sᶜ) ((A.rep D).act a b s).graph := let ⟨_, _, off, k⟩ := A.exists_form h; (k _).2.2 ▸ (k _).2.1.on off
  have reg : Nets.Regular (A := fun _ => A.A) (fun _ => 1) fun _ => ((A.frames D).lattice.cut θ).mod := fun a k => by
    simp only [homology_frames A z]; exact Lifting.Tiny.zero
  have zero := Lifting.Degrees.Mod.homology_of_ranks (ranks_times (A.frames _) q lies (fun _ => On.inl (Y.on_frame _)) θ) chain
  rw [Asymptotics.isLittleO_const_const_iff.1 (reg.net (fun _ => A.A.isNet_pow k i) a), mul_zero] at zero
  have image (D) : (E.emb D).act (lat (Y.frame D ⊓ (E.Q ⊓ m).pow _)) = lat m • E.pack.act ((Y.gauss.jet D H).act (lat (Y.frame D))) := by
    have f := On.mono (Y.on_frame D) E.sites_subset_compl_spare; have j := On.mono (Y.gauss.on_jet D H) E.sites_subset_compl_spare
    have g : On (Y.sites ∪ Sᶜ ∪ E.spare) (Y.frame D ⊓ E.Q.pow _) := (On _).inf (On.inl (On.inl (Y.on_frame D))) ((On _).pow (On.inr E.on_Q))
    rw [Cover.Lengths.pow_inf, ← inf_assoc, ← lat_smul_lat (On.indep_compl g o).symm, act_lat_smul o (On.mono (E.on_emb D) (by grind)) (lies_lat.2 g),
      ← lat_smul_lat (On.indep_compl E.on_Q f), act_comp, act_lat_smul (by simpa using E.on_Q) j (lies_lat.2 f),
      (E.pack_spec (Lies.act (lies_lat.2 f) j) (Y.gauss.jet_within H (Y.gauss_lattice D).ge.within)).1]
  have R (D) : E.M m D = lat m • E.pack.act (lat (Sections.secs D H Y)) := by rw [c.M_eq, (E.pack_lat (On.mono on_sites_frameSections E.sites_subset_compl_spare)).1]; simp [End.R, one, -Hom.map_image]
  have l (a) : (E.emb _).act (lat (Y.frame (D + hodge n a) ⊓ (E.Q ⊓ m).pow _)) ≤ E.M m (D + hodge n a) := le_lat_iff.2
    ⟨by simp [image, Y.gauss.image_jet, End.R, one, -Hom.map_image, -act_comp, -smul_eq_mul, Sections.secs], by
      grw [inf_le_left, act_comp, ← Y.gauss_lattice, Y.gauss.jet_le, lat_le_ball]; simpa [hodge, flat] using E.pack_le⟩
  have s : ((times (A.frames _) q lies).lattice.cut θ).Sends (plainCut (stable c u sub) p) _ :=
    (Lifting.Rep.Commutes.map (R' := plainRep (E.action A sub)) (φ := fun _ => E.emb _) (X := ⊤) (fun _ _ s x h _ => by
      simpa only [one, onMap_perm_one] using! congr($(E.action_emb A sub h D) x)) Data.sub).mono (fun _ => by simp) |>.sends l
        fun a => (act_twist ..).trans_le (twist_le_twist (le_abs_self _) (l a))
  have x := (Lifting.Degrees.Mod.abs_homology_sub_le chain s.hom).trans <| sum_nonpos fun I _ => by
    have h := le #I (card_finset_fin_le I)
    rw [Lifting.isoError_eq_sub, s.rank_hom, Lifting.Rep.Pair.len_mod, Lifting.Rep.Pair.len_mod]
    change size |θ| (lat (Y.frame _ ⊓ _)) + size θ (E.M m _) - 2 * len ((E.emb _).act (lat (Y.frame _ ⊓ _))) (twist θ (E.M m _)) ≤ 0
    rw [image, act_jet_lat (by simp [hodge, flat]) h, ← R, ← size, abs_of_nonneg p, size_eq_mul p, size_eq_mul p, freeRk_lat, freeRk_lat, c.rk_eq h,
      rk_inf_pow (On.indep_compl (On.inl (Y.on_frame _)) q), (On.indep_compl (On.inr E.on_Q) o).rk_inf, Y.rk_frame, unit]
    linarith
  rw [zero, homology_plain _ _ chain] at x
  linarith [(abs_le.1 x).1]

end End
end SteinbergForms.Crossing.Diagonal
