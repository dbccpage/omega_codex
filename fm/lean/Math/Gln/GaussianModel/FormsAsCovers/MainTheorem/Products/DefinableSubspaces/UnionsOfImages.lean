import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.ManyMapsCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SpanImageApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratedModule

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Union
open Summit.Model (dim)
open Roofs (Cv)

variable {P ι α : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {η B B' : ℝ} {E W : Stage F} {g : Point} {m : Mult ι}

instance {Y : X.Over} {M : Y.Mod H} {n₀} : Preorder (Load n₀ M) where
  le L L' := ∀ ⦃q : ℕ⦄ ⦃a h : Deg H⦄ ⦃V : Submodule Y.Cᵐᵒᵖ ((power M (Fin q)).obj a)⦄ ⦃m x⦄, L.Covers h V m x → L'.Covers h V m x
  le_refl _ _ _ _ _ _ _ := id
  le_trans _ _ _ u v _ _ _ _ _ _ k := v (u k)

def AreLight (L : ∀ n, Load F.n₀ (E.M n)) (B : ℝ) : Prop := ∀ᶠ n in F.𝒰, IsLight (E.M n) (L n).M' (L n).w (B * E.unit n / X.vol (F.deg 1 n))

def Solves (L : ∀ n, Load F.n₀ (E.M n)) (g : Point) (N : (E.pow m).Sub) (η : ℝ) : Prop := ∃ (e : Point) (s : ι → Deg H) (k : ℕ), e .slow = 0 ∧ (∀ i, e i < g i) ∧ F.Near e s ∧
  ∀ᶠ n in F.𝒰, (L n).Covers (κ := Fin (m.q n)) (s n) ((N n).1 (F.deg g n)) k ((N.size g - η) * (E.pow m).unit n)

variable {L : ∀ n, Load F.n₀ (E.M n)} {N : (E.pow m).Sub}

theorem AreLight.mono (h : AreLight L B) (l : B ≤ B') : AreLight L B' := Eventually.mono h fun n h =>
  ⟨fun c => have := Model.dim_nonneg.trans_eq (vol_eq (X := X) c).symm; (h.size c).trans (by have := (L n).pos; have := E.pos n; have := vol_pos F n; gcongr), h.kernels⟩

abbrev AreLight.stage (h : AreLight L B) (full : F.IsFull) : Stage F := ⟨_, _, _, fun n => mul_pos (L n).pos (E.pos n), isTame full (L · |>.pos) (L · |>.isSheaf) h⟩

def AreLight.copy (h : AreLight L B) (full : F.IsFull) : Lat.Copy E (h.stage full) :=
  .ofLevels (L · |>.copy) (fun n => (mul_div_cancel_right₀ _ (E.pos n).ne').symm) (L · |>.keeps)

theorem AreLight.lim_pow (h : AreLight L B) (full : F.IsFull) (n a p) : ((h.copy full).pow m).lim n a a p = ((L n).copy.pow (Fin (m.q n))).lim a a p :=
  LinearMap.ext fun v => funext fun i => (Rough.Copy.pow_apply (f := (h.copy full).level n) (sum_cell (M := E.M n) p) v i).trans
    (Rough.Copy.pow_apply (f := (L n).copy) (sum_cell (M := E.M n) p) v i).symm

theorem exists_loads (h : (Stage.plain _).Formula g N) (pos : 0 < η) (z : 0 < B) : ∃ L, AreLight L B ∧ Solves L g N (5 * η) := by
  obtain ⟨ν, ν1, A, A0, site⟩ := exists_lies h pos
  obtain ⟨K, le⟩ := Finite.exists_le fun i => (g i : ℝ)
  have g0 : g.Pos := h.isDef.has
  obtain ⟨C, C0, slim⟩ := exists_eventually_isSlim E ((NNRat.cast_pos.2 (g0 .one)).trans_le (le _))
  obtain ⟨j, many⟩ : ∃ j : ℕ, A * C / B ≤ j + 1 := (exists_nat_ge _).imp fun _ l => le_add_of_le_of_nonneg l zero_le_one
  let p (k : ℕ) : Point := Function.update g .slow (g .slow / (k + 1))
  obtain ⟨f, top, fits⟩ := F.exists_diagonal (p := fun k n => ∃ L : Load F.n₀ (E.M n), IsLight (E.M n) L.M' L.w (B * E.unit n / X.vol (F.deg 1 n)) ∧
      L.Covers (κ := Fin (m.q n)) (F.deg (ν • p k) n) ((N n).1 (F.deg g n)) j ((N.size g - 5 * η) * (E.pow m).unit n)) fun k => by
    have p0 : (p k).Pos := fun i => by have := g0 i; cases i <;> simp [p] <;> positivity
    have up : p k + Dir.slow.by (k * p k .slow) = g := funext fun i => by cases i <;> simp [p]; field_simp; ring
    have low i : (ν • p k) i ≤ g i := (mul_le_of_le_one_left zero_le ν1.le).trans (le_self_add.trans_eq (congrFun up i))
    filter_upwards [site _ k p0 up, (slim 1 one_pos).self_of_nhds _ k p0 (up.symm ▸ le), (tendsto_dim (E.pow m) g0 (F.near_deg g)).eventually_const_lt
      ((sub_lt_self (N.size g) (show 0 < 5 * η by positivity)).trans_le (Sub.size_mono g le_top))] with n site slim l
    have unit := E.pos n
    have vol := vol_pos F n
    rw [lt_div_iff₀ ((E.pow m).pos n)] at l
    refine exists_load (sheaf E n) (cv_frame_deg ..) (convex_smul_deg_sub_deg F (K := 1) (g := ν • p k) (e := g) (fun i => by rw [one_mul]; exact mod_cast low i) n).is (by positivity) l.le
      fun z => site _ (mul_pos z (by positivity)) ?_
    rw [show dim ((E.pow m).M n) _ = _ from dim_power _ _]
    grw [slim.size (cv_frame_deg F (p k) n) (cv_frame_deg F (p k) n).is, ← many]; exact le_of_eq (by field_simp)
  have _ n : Nonempty (Load F.n₀ (E.M n)) := ⟨.refl ⟨E.isTame.plain n, E.isTame.regular n, E.isTame.thick n⟩⟩
  obtain ⟨L, fits⟩ := Filter.skolem.1 fits
  refine ⟨L, fits.mono fun _ => And.left, ν • Function.update g .slow 0, _, j, by simp, fun i => ?_, near_of_tendsto (x := fun n => ν • p (f n)) fun i => ?_, fits.mono fun _ => And.right⟩
  · by_cases e : i = .slow <;> simp [e, g0 _, ν1]
  · cases i <;> try exact tendsto_const_nhds
    simpa [p, div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp top).const_mul (g .slow : ℝ)).const_mul (ν : ℝ)

theorem exists_formula (c : Lat.Copy E W) {N : E.Sub} (h : E.plain.Formula g N) (pos : 0 < η) : ∃ N', W.plain.Formula g N' ∧ N.size g - η ≤ N'.size g ∧
    ∀ᶠ n in F.𝒰, (fixingMaps ((N n).1 (F.deg g n))).MapsTo (c.lim n _ _) (fixingMaps ((N' n).1 (F.deg g n))) := by
  have m : c.Maps c.corner E.plain W.plain :=
    ⟨Family.isFine_plain _, Family.isFine_plain _, c.isCorner, trivial, id, fun p => .bot p.pos, fun _ => ⟨_, trivial, c.takes_endo _⟩, fun _ => False.elim⟩
  obtain ⟨I, k, t⟩ := m.exists_tracks h.isDef
  obtain ⟨N', f, mem, l⟩ := ((add_zero g ▸ k.plain_map c.corner : W.plain.Def g _).frequently.and_eventually ((eventually_mem _).and (eventually_excess_lt₂ g _ pos))).exists
  rw [excess_eq_size_sub_size_of_le (Order.Ideal.principal_le_iff.2 mem), t.size c.isCorner, Sub.size_principal, Sub.size_principal] at l
  obtain ⟨C, i, le⟩ := mem
  obtain ⟨A, a, A', -, -, b, holds⟩ := Copy.Tracks.iff.1 t N (le_refl N) C i
  refine ⟨N', f, by linarith, holds.first.mono fun n k p fix v z => ?_⟩
  obtain ⟨y, i, rfl⟩ := (c.isCorner.push k.1 A').le ((le.trans (c.corner.gc_push.monotone_l b)) n _ z)
  have := k.upper (u := p - LinearMap.id) (fun v i => by simp [fix v (a n _ i)]) i
  rw [map_sub, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  exact congr($(c.comp k.1 k.1 .id p) y).symm.trans this

theorem exists_endomorphisms_iSup_push (c : Lat.Copy E W) {N : E.Sub} {e s k x} (near : F.Near e s)
    (h : ∀ᶠ n in F.𝒰, Fills (W.M n) (s n) (c.lim n _ _ '' fixingMaps ((N n).1 (F.deg g n))) k (x * W.unit n)) : ∃ u : Fin (k + 1) → W.Endo e,
      x ≤ Sub.size (⨆ l, (u l).push ⊤) g ∧ ∀ {I I' π} l, N ∈ I → c.Tracks g I I' → c.IsCorner π → Sits g (.principal ((u l).push ⊤)) (π.map I') := by
  have _ n : Nonempty (Shifted (W.M n) (s n)) := ⟨0, by simp⟩
  obtain ⟨u, h⟩ := Filter.skolem.1 (h.mono fun _ => Fills.out)
  refine ⟨fun l => ⟨s, near, (u · l)⟩, ge_of_tendsto (Sub.tendsto_size ..) (h.mono fun n h => (le_div_iff₀ (W.pos n)).2 (h.2.trans (relLength_mono₂ ?_ le_rfl))), fun {I I' π} l mem t corner => ?_⟩
  · exact (iSup_mono fun _ => (LinearMap.range_eq_map _).le).trans (Sub.iSup_apply (fun l => Endo.push (E := W) ⟨s, near, (u · l)⟩ ⊤) n _).ge
  obtain ⟨A, -, A', i, le, -, holds⟩ := Copy.Tracks.iff.1 t N mem ⊥ I'.bot_mem
  refine .mono (excess_principal_le_of_eventually ((h.and holds.first).mono fun n ⟨h, k⟩ => (relLength_eq_zero_of_le ?_).trans_le (zero_mul _).ge)) le_rfl (Order.Ideal.principal_le_iff.2 (mem_image π.gc_push.monotone_l i))
  obtain ⟨p, q⟩ := exists_projection k.fg
  rintro _ ⟨y, -, rfl⟩
  exact (corner.push k.1 A').ge ⟨_, k.lower (u := p) k.1 q.range.le ⟨_, h.1 _ ⟨p, fun v m => q.map_id v (le n _ m), rfl⟩ l y⟩, h.1 _ ⟨.id, fun _ _ => rfl, rfl⟩ l y⟩

variable (full : F.IsFull) [Countable α]
include full

theorem AreLight.exists_next (light : AreLight L B) (h : (Stage.plain _).Formula g N) (pos : 0 < η) (z : 0 < B') : ∃ L' ≥ L, AreLight L' (B + B') ∧ Solves L' g N η := by
  have q : 0 < η / 6 := by positivity
  obtain ⟨N', f, size, maps⟩ := exists_formula ((light.copy full).pow m) h q
  obtain ⟨L', next, e, s, k, slow, low, near, covers⟩ := exists_loads (E := light.stage full) f q z
  refine ⟨fun n => (L n).trans (L' n), fun n _ _ _ _ _ _ k => k.trans _, (Eventually.and light next).mono fun n h => ?_, e, s, k, slow, low, near,
    (covers.and maps).mono fun n h => Load.Covers.after (L := L n) h.1 (fun p i => light.lim_pow full n _ p ▸ h.2 i) ?_⟩
  · rw [add_mul, add_div]; exact h.1.trans (Eq.subst (motive := IsLight _ _ _) (by dsimp only; ring) h.2) (L' n).pos.le
  · exact le_trans (le_of_eq (by dsimp only; ring)) (mul_le_mul_of_nonneg_right (sub_le_sub_right size _) (((light.stage full).pow m).pos n).le)

theorem exists_solves {g : α → Point} {N : α → (E.pow m).Sub} {η : α → ℝ} (h : ∀ k, (Stage.plain _).Formula (g k) (N k)) (pos : ∀ k, 0 < η k) :
    ∃ L, AreLight L 1 ∧ ∀ k, Solves L (g k) (N k) (η k) := by
  have := Encodable.ofCountable α
  let T := {L : ∀ n, Load F.n₀ (E.M n) // ∃ B < 1, AreLight L B}
  obtain ⟨L, mono, solves⟩ : ∃ L : ℕ → T, Monotone L ∧ ∀ k, Solves (L (Encodable.encode k + 1)).1 (g k) (N k) (η k) := by
    let D k : Order.Cofinal T := ⟨{L | Solves L.1 (g k) (N k) (η k)}, fun ⟨_, B, l, light⟩ =>
      let ⟨L, le, light, s⟩ := light.exists_next full (h k) (pos k) (half_pos (sub_pos.2 l)); ⟨⟨L, _, by linarith, light⟩, s, le⟩⟩
    have L : T := ⟨fun n => .refl ⟨E.isTame.plain n, E.isTame.regular n, E.isTame.thick n⟩, 0, one_pos, .of_forall fun n => isLight_refl (M := E.M n) (by simp)⟩
    exact ⟨_, Order.sequenceOfCofinals.monotone L D, Order.sequenceOfCofinals.encode_mem L D⟩
  obtain ⟨f, top, light⟩ := F.exists_diagonal fun j => show AreLight (L j).1 1 from let ⟨_, l, h⟩ := (L j).2; h.mono l.le
  refine ⟨fun n => (L (f n)).1 n, light, fun k => ?_⟩
  obtain ⟨e, s, j, slow, low, near, covers⟩ := solves k
  exact ⟨e, s, j, slow, low, near, (covers.and (top.eventually_ge_atTop (Encodable.encode k + 1))).mono fun n h => mono h.2 n h.1⟩

theorem exists_images {g : α → Point} {I : α → (E.pow m).Part} (h : ∀ k, (Stage.plain _).Def (g k) (I k)) : ∃ (D : Stage F) (c : Lat.Copy E D), ∀ k,
    ∃ U : (D.pow m).Images (g k), ∀ {I'}, (c.pow m).Tracks (g k) (I k) I' → gap (g k) ((c.corner.pow m).map I') U.part = 0 := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  choose N f mem near using fun x : α × ℕ => ((h x.1).frequently.and_eventually ((eventually_mem _).and (eventually_excess_lt₂ (g x.1) _ (pos x.2)))).exists
  obtain ⟨L, light, solves⟩ := exists_solves full f (pos ·.2)
  choose e s r slow low tiny covers using solves
  have key x := exists_endomorphisms_iSup_push ((light.copy full).pow m) (N := N x) (g := g x.1) (x := (N x).size (g x.1) - 1 / (x.2 + 1)) (tiny x) ((covers x).mono fun n h =>
    Fills.mono h (Set.image_subset_iff.2 fun p i => ⟨p, i, (light.lim_pow full n _ p).symm⟩) (le_of_eq (by dsimp only; ring)))
  generalize light.copy full = c at key
  generalize light.stage full = D at c key
  choose u size sits using key
  refine ⟨D, c, fun k => ?_⟩
  have : Nonempty (Σ j, Fin (r (k, j) + 1)) := ⟨0, 0⟩
  let U : (D.pow m).Images (g k) := ⟨fun x : Σ j, Fin (r (k, j) + 1) => u (k, x.1) x.2, fun _ => slow _, fun x => low (k, x.1)⟩
  refine ⟨U, fun {I'} t => ?_⟩
  have le : Sits (g k) U.part ((c.corner.pow m).map I') := .iSup_le fun x => sits (k, x.1) x.2 (mem _) t (c.isCorner.pow m)
  refine gap_eq_zero.2 ⟨le_of_forall_pos_le_add fun ε p => ?_, le⟩
  obtain ⟨j, small⟩ := exists_nat_one_div_lt (half_pos p)
  have one : _ ≤ U.part.size (g k) := (size (k, j)).trans <| le_value (Sub.size_mono _) <| by
    rw [← Finset.sup_univ_eq_iSup, Order.Ideal.finsetSup_mem_iff]; exact fun l _ => Order.Ideal.principal_le_iff.1 (le_iSup_of_le ⟨j, l⟩ le_rfl)
  have two := near (k, j)
  rw [excess_eq_size_sub_size_of_le (Order.Ideal.principal_le_iff.2 (mem _)), Sub.size_principal] at two
  linarith [size_sub (g k) ((c.corner.pow m).map I') U.part, le.eq, t.size (c.isCorner.pow m)]

end FormsAsCovers.Summit.Products.Bridges
