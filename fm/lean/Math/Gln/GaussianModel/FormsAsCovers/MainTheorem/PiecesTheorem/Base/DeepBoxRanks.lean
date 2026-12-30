import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.InvariantProfile
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SquareOfCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SmallHeights
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Filter Topology Legs FormsAsCovers.Tuples
open Grand.Volume (Exact)
open FormsAsCovers.Bound.Base (Has value has_value)
variable {L L' Ω : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Z : GaussianFoundations.Flow} {ι κ : Type} [Finite ι] [Finite κ]
  {G : Type} [Group G] [TopologicalSpace G] {z : Zone Z G} {m : ℕ} {X Y : Ω.Sub ι} {T θ ε : ℝ}

theorem under_value {φ : Spec Ω Ω} {x y} (h : Has φ x y) (l : under x X ≤ Y) {v} (m : v ∈ φ X) : (y <| v ·) ∈ φ Y := by
  simpa using Bound.Base.transfer (X := X) (Y := Y) (fun _ : ι => h) 1 1 (fun u m => by simpa using l (mem_under.2 ⟨u, m, rfl⟩)) m

theorem Doubled.rk_map_le [Products Ω] {c : GaussianFoundations.Curve L' Z} (D : Doubled Ω c) [Exact D.k] (b : z.OddSiteBox c m) (f : Mat ι κ)
    (h : ∀ R : Set Site, R.Countable → ∃ A S, On Rᶜ (D.leg true A) ∧ rk A < 1 ∧ Bdl ((funs c).incl A) ∧ ht ((funs c).incl A) ≤ T * (1 - rk A) ∧ D.plane.B S ∧
      (rk X - θ) * (1 - rk A) + 2 * exc S (X ⊔ (D.leg true A).pow ι) ≤ exc S ((D.leg true A).pow ι)) :
    rk (X.map f) ≤ rk ((b.val D X).map f) + θ + Nat.card κ * (T / b.k) := by
  obtain ⟨⟨R, r, x⟩, U, u, w⟩ := And.intro (exists_on X) (exists_on ((b.val D X).map f))
  replace r := r.union (u.preimage b.j.injective)
  obtain ⟨A, S, o, lt, bdl, low, s, big⟩ := h _ r
  have deep := b.rk_meet_le D bdl (Class.map (f := f) _ s)
  have slow := (b.extends_val D).slow (A.pow ι)
  simp only [Place.meet, Lax.map_pow] at deep; rw [Lax.map_pow, Lax.map_pow (b.place D).slow.toLax] at slow
  grw [low, ← (D.leg true).rk_eq A] at deep; rw [← (D.leg true).rk_eq A] at lt big
  change b.val D ((D.leg true A).pow ι) = _ at slow
  generalize (b.place D).slow A = J at deep slow; generalize D.leg true A = K at *
  obtain ⟨e, mem, off, idem, rfl, const⟩ : ∃ e ∈ (D.residues z le_rfl).ring, Lies (R ∪ b.j ⁻¹' U)ᶜ e ∧ e * e = e ∧ e.range = K ∧ D.k e.ker := by
    obtain ⟨⟨e, mem, i, rfl, k⟩, V, sub, v, fix⟩ := And.intro ((D.residues z le_rfl).exists_proj K) o
    obtain ⟨g, same, off⟩ := Near.Diagonal.exists_move v r (Set.subset_compl_iff_disjoint_right.1 sub) (Nominal.lies e)
    exact ⟨g • e, Doubled.mem_ring.2 fun σ m => ⟨g • value (D.val σ) e, by rw [Has, Op.graph_smul, Op.graph_smul, D.val_perm, has_value (Doubled.mem_ring.1 mem σ m)]⟩,
      off, by rw [← smul_mul', i], by simpa using fix g same, by simpa using k⟩
  have has := has_value (b.integral D (D.integral le_rfl b ⟨e, mem⟩))
  have split : b.val D (X ⊔ e.range.pow ι) ≤ b.val D (X ⊓ e.ker.pow ι) ⊔ J.pow ι := fun v m => by
    refine Lin.Sub.mem_sup.2 ⟨_, under_value (Bound.Base.has_one.sub has) (fun _ m => ?_) m, _, slow ▸ under_value has (fun _ m => ?_) m, by ext; simp⟩ <;>
      obtain ⟨v, k, rfl⟩ := mem_under.1 m
    · obtain ⟨u, a, v, k', rfl⟩ := Lin.Sub.mem_sup.1 k
      refine Lin.Sub.mem_inf.2 ⟨?_, Lin.Sub.mem_pow.2 fun _ => by simp [← Op.mul_apply, idem]⟩
      convert sub_mem a (under_le (On.mono x le_sup_left) off (mem_under.2 ⟨u, a, rfl⟩)) using 1
      ext i; simp [(Op.mem_range_idem idem).1 (Lin.Sub.mem_pow.1 k' i)]
    · exact Lin.Sub.mem_pow.2 fun _ => Op.mem_range.2 ⟨_, rfl⟩
  have i {κ : Type} [Finite κ] {X : Ω.Sub κ} (x : On R X) := rk_sup_pow (On.indep_compl (On.mono x le_sup_left) o)
  have down (K : Ω.Sub Unit) := Lin.Sub.map_le_iff.2 (pow_le_comap K f)
  have small : exc (TestsBoundedBy.move b.j (S.map f)) (J.pow κ) ≤ exc S (X ⊔ e.range.pow ι) + (1 - rk e.range) * rk ((b.val D X).map f) := by
    have r := rk_meet_pow (On.indep_compl w (On.mono (on_move b.j (X := e.ker) (Class.comap _ (Op.lies_iff.1 off))) (by simp)))
    have sub : (b.val D (X ⊔ e.range.pow ι)).map f ≤ (b.val D X).map f ⊓ (TestsBoundedBy.move b.j e.ker).pow κ ⊔ J.pow κ := by
      grw [split, Lin.Sub.map_sup, down, Lax.inf_le, Lax.map_pow, (b.extends_val D).fast (SubField.sup_left const)]
      exact sup_le_sup_right (le_inf (Lin.Sub.map_mono _ inf_le_left) ((Lin.Sub.map_mono _ inf_le_right).trans (down _))) _
    grw [excess_triangle₄ _ ((b.val D (X ⊔ e.range.pow ι)).map f), excess_mono₃ sub le_rfl, excess_sup_le₂, excess_self₃, excess_le_rk₂ (_ ⊓ _), r, Hom.map_map, excess_map_le₃,
      ← (b.extends_val D).fast s, Spec.excess_spec_le, Emb.rk_eq]
    simp [Op.rk_ker]
  have large : exc (X.map f) (S.map f ⊔ e.range.pow κ) ≤ exc X (S ⊔ e.range.pow ι) := by grw [← down, ← Lin.Sub.map_sup, excess_map_le₃]
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, Emb.rk_eq] at small; simp only [exc, sup_left_comm S] at small large big
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 lt)
  rw [inf_comm (e.range.pow κ), mul_div_right_comm] at deep
  linarith [i x, i (Class.map (f := f) _ x), rk_sup_add_inf (S.map f) (e.range.pow κ), rk_pow (ι := κ) e.range, rk_pow (ι := ι) e.range,
    rk_mono (sup_le_sup_left (le_sup_right (a := S.map f) (b := e.range.pow κ)) (X.map f)), rk_mono (sup_le_sup_left (le_sup_right (a := S) (b := e.range.pow ι)) X)]

open Closed Powers RankTwoForms.Slopes in
theorem ContainsCurveConstants.rk_map_le_slow [Products Ω] {N : Integers.Cover (Grand.thetaCode L) Z} {R : Integers.Realisation N L'} {k : SubField Ω} [Exact k] {σ} (H : ContainsCurveConstants R k σ)
    {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {F : CoverField L} [IsCover F] (E : Closed.Surface Ω' F) (τ : SitedFieldEmbedding Ω' Ω) (up : SitedFieldEmbedding F.lin (CoverField.of N).lin) (const : E.k ≤ k.preimage τ)
    (same : ∀ A : F.lin.Sub Unit, (CoverField.of N).incl (up A) = F.incl A) (legs : ∀ b {ι : Type} [Finite ι] (A : F.lin.Sub ι), τ (E.σ (Closed.leg F b A)) = H.leg b (old R (up A)))
    (b : z.OddSiteBox R.curve m) (f : Mat ι κ) (t : 0 < T) (e : 0 < ε) 
    (h : ∃ Y, dist (τ Y) X ≤ ε ∧ Maass.tiltHt T ((E.height true).emb Y) ≤ ε * T) :
    rk (X.map f) ≤ rk ((b.val H.doubled X).map f) + 6 * ε + Nat.card κ * (2 * T / b.k) := by
  obtain ⟨Y, near, low⟩ := h
  have close {X Y : Ω.Sub ι} (l : dist X Y ≤ ε) : rk (X.map f) ≤ rk (Y.map f) + ε := by
    linarith [excess_swap₂ (X.map f) (Y.map f), exc_nonneg (Y.map f) (X.map f), excess_map_le₃ f X Y, excess_le_dist₂ X Y]
  have := H.doubled.rk_map_le (X := τ Y) (T := 2 * T) (θ := 4 * ε) b f fun U u => ?_
  · linarith [close ((dist_comm ..).trans_le near), close (((b.val H.doubled).dist_le ..).trans near)]
  set C := E.curve true
  replace low : C.frames.tilt T T Y ≤ ε * T := (C.tiltHt_eq t Y).ge.trans low
  have pos := mul_pos e t
  obtain ⟨P, ⟨bdl, le, B, -, g, eq⟩, mem, off, few, fair⟩ := (((coverSubfieldFamily F).frequently t).and_eventually (((pads F).mem T).and (eventually_map.1 <|
    (C.frames.off T u).and <| ((C.frames.cost_tendsto_corank_add_tilt t.le t Y).eventually_le_const (u := T * (Nat.card ι - rk Y + 2 * ε)) (by linarith)).and <|
    (C.frames.cost_tendsto_corank_add_tilt le_rfl t (⊥ : Lin.Sub _ ι)).eventually_const_le (u := T * (Nat.card ι - 2 * ε))
      (by rw [rk_bot]; linarith [show 0 ≤ C.frames.tilt 0 T (⊥ : Lin.Sub _ ι) from (C.frames.gauge le_rfl t).nonneg _])))).exists
  have pad : (C.ext.pad P).A = C.a (perm g B) := (Ext.pad_A _ mem).trans (eq ▸ C.emb_incl _)
  rw [Pad.r, ← eq, Emb.rk_eq] at le; rw [← eq] at bdl
  generalize C.ext.pad P = Q at *; generalize perm g B = A at *
  have eq : H.leg true (old R (up A)) = τ Q.A := pad ▸ (legs true A).symm
  have rank : rk A = rk Q.A := by simp [pad]
  obtain ⟨S, s, best⟩ := Q.exists_sections C.k (add_pos t t).le Y
  refine ⟨old R (up A), τ S, eq ▸ SitedFieldEmbedding.on _ off, by simpa [rank] using Q.rk_lt, by rwa [incl_eq_ext_incl, same, R.ext.bdl_iff], by rwa [incl_eq_ext_incl, same, R.ext.ht_eq bdl, Emb.rk_eq, Emb.rk_eq], ?_, ?_⟩
  · suffices C.k ≤ H.doubled.plane.B.preimage τ from this s
    refine sup_le (fun _ _ _ x => SubField.sup_left (F := k) (const x)) ((SitedFieldEmbedding.range_le _).2 fun _ _ A => ?_)
    exact (congrArg (H.doubled.plane.B ·) (legs false A)).mpr (H.doubled.plane.fast_mem _)
  simp only [eq, Emb.rk_eq, rank, ← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq]
  have a := Q.κ_pos; have r := Q.r_pos
  grw [Pad.cost, le_div_iff₀ (by positivity), Maass.rawHull_le (by positivity) s, bot_sup_eq] at fair
  rw [← sub_eq_iff_eq_add, eq_div_iff a.ne'] at best
  change _ * Q.r + _ ≤ _
  exact le_of_mul_le_mul_left (by linear_combination fair - best + Q.κ * Q.r * few) (mul_pos t a)

theorem ContainsCurveConstants.rk_map_le [Products Ω] {N : Integers.Cover (Grand.thetaCode L) Z} {R : Integers.Realisation N L'} {k : SubField Ω} [Exact k] {σ} (H : ContainsCurveConstants R k σ)
    (b : z.OddSiteBox R.curve m) (f : Mat ι κ) (t : 0 < T) (e : 0 < ε) (h : H.generic.Small T ε X) :
    rk (X.map f) ≤ rk ((b.val H.doubled X).map f) + 6 * ε + Nat.card κ * (2 * T / b.k) :=
  H.rk_map_le_slow H.generic.surface (k ⊔ σ.range).incl (.id _) le_rfl (fun _ => rfl) (fun s _ _ A => (H.generic.incl_surface _).trans (H.leg_eq_closed_leg s A).symm) b f t e (h.imp fun _ => .imp_right (· true))

end FormsAsCovers.Summit.Prime
