import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.BoundedPencils
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.GenericProportions
import Gln.GaussianModel.RankTwo.SecondReduction.Defs

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Frames ValuedField Filter Topology HugePrime

theorem Frames.exists_complete {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓒 : Class (Data.lin K)} {𝓡 : LimitClosedClass K} {T} {w : Weight P} {N X Z} {Λ ε : ℝ}
    (r : ∀ Y : K.Mod Unit, 𝓡.Mem Y ↔ Y ∈ closure {U | 𝓒 U}) (h : 𝓡.Sees T w N Z) (u : N ≲ᵤ Z) (n : 𝓒 N) (t : T.Countable) (o : Lies Tᶜ N) (x : Lies Tᶜ X)
    (i : X ≤ N) (v : N ≲ X) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ M, 𝓒 M ∧ M ≤ N ∧ N ≲ M ∧ len M X + Λ * len X M ≤ len N X + ε ∧ w.lenShare Z M ≤ (1 + Λ) * w.lenShare Z X + ε := by
  obtain ⟨Y, y, -, hi, lo, a, b⟩ := h.exists_mem_len_le l ((r N).2 (subset_closure n)) t o x i v (half_pos e)
  have := mem_closure_iff_nhdsWithin_neBot.1 <| inf_of_le_left hi ▸
    map_mem_closure (f := (· ⊓ N)) (t := {U | 𝓒 U ∧ U ≤ N}) (by fun_prop) ((r Y).1 y) fun U h => ⟨𝓒.inf h n, inf_le_right⟩
  have c := ((w.continuousOn_lenShare Z Y (show Y ≲ᵤ Z by within_all)).mono (s := {U | 𝓒 U ∧ U ≤ N}) fun U ⟨_, _⟩ => show U ≲ᵤ Z by within_all).tendsto
  have d := (tendsto_id.len tendsto_const_nhds (hi.trans_within v)).add ((tendsto_const_nhds.len tendsto_id (i.trans_within lo)).const_mul Λ)
  obtain ⟨M, ⟨m, hi⟩, c, d, near⟩ := (eventually_mem_nhdsWithin.and ((c.eventually_le_const (u := (1 + Λ) * w.lenShare Z X + ε) (by linarith)).and
    (((d.eventually_le_const (u := len N X + ε) (by linarith)).and (eventually_within Y)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨M, m, hi, lo.trans near.2, d, c⟩

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}

variable (Y) in
abbrev Piece.IsDense (N : Piece S) {F : Far W} [F.Principal] (f : SitedFieldEmbedding S.const.lin F.K) {Ψ} (P : F.PrimePolys Ψ) : Prop :=
  Frames.IsDense P.row F.gauss F.w F.plane (f N.C) (N.kernel Y F f) fun g k => N.kernel Y F f (Dense.collisionPt F g k)

theorem Piece.hasFrames_of {N : Piece S} {F : Far W} [F.Principal] {f} {𝓕 : Class F.K} (copy : ∀ g ⦃ι : Type⦄ [Finite ι] ⦃X : F.K.Sub ι⦄, 𝓕 X → 𝓕 (perm g X))
    (source : 𝓕 (f N.C)) (fixed : ∀ g k, 𝓕 (N.kernel Y F f (Dense.collisionPt F g k)))
    (plain : ∀ T : Set Site, T.Countable → ∀ n J, 𝓕 J → Solvable 𝓕.mods T ((ball 0 : F.K.Mod Unit).right (Fin n)) J)
    (line : ∀ T : Set Site, T.Countable → ∃ Ψ, ∃ P : F.PrimePolys Ψ, Disjoint P.sites T ∧ N.IsDense Y f P ∧ (∀ k a, 𝓕.HasMap (P.toActs.cut (Fin k) a)) ∧
      (∀ n D k, 0 ≤ D → 𝓕 (P.scaled.zeros (Fin n) D k)) ∧ ∀ k n J, 𝓕 J → Solvable 𝓕.mods P.sites ((P.scaled.lattice (Fin k)).right (Fin n)) J) :
    N.HasFrames Y f 𝓕.mods where
  plain := Class.submoduleClass_lat source
  twist t := Class.submoduleClass_twist t
  complete {w o X₀ X b Λ ε} := fun ⟨x, hi, lo⟩ case m r i v l e => by
    obtain ⟨T, t, a, a'⟩ := Site.exists_large ((eventually_lies X₀).and (eventually_lies X))
    obtain ⟨Ψ, P, d, h, cut, zeros, -⟩ := line T t
    let 𝓡 := LimitClosedClass.ofClass 𝓕.mods (fun g => Class.modules_move_of_perm_invariant (copy g)) Class.submoduleClass_twist
    have mem {ι : Type} [Finite ι] {X : F.K.Sub ι} (h : 𝓕 X) : 𝓡.Mem (sub X) := subset_closure (Class.submoduleClass_sub h)
    have := h.hasLim
    refine exists_complete (𝓡 := 𝓡) (fun _ => .rfl) ?_ ⟨b, fun z => le_sup_of_le_left (twist_le_twist (r _).2 le_rfl)⟩ x P.countable
      (Lies.compl a d) (Lies.compl a' d) i v l e
    obtain rfl | ⟨rfl, rfl⟩ := case
    · have : (atTop.curry atTop : Filter (ℕ × ℝ)).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
      exact h.exponents.sees (Lies.compl a d) (subset_closure x) hi lo (fun _ => mem (fixed ..)) m r
    · exact (h.pencils P.scaled fixed zeros).sees mem (subset_closure x) (Lies.compl a d) hi lo
        (fun k => P.scaled.stairs (fun a => mem ((cut k a).image 𝓕.top)) fun a => mem ((cut k a).preimage 𝓕.bot)) (r (1 : Lattices.G)).1
  flat_points {ρ δ k γ θ} flat r0 d0 k0 g t0 := by
    obtain ⟨Ψ, P, -, h, -⟩ := line ∅ Set.countable_empty
    have lim := h.hasLim
    obtain ⟨s, ⟨s0, small⟩, double⟩ := exists_small_depth (g := F.w) (A := N.kernel Y F f) (α := Unit) k0 t0
    obtain ⟨n, n0, y, near⟩ := h.exponents.exists_sample (B := fun g k => N.kernel Y F f (Dense.collisionPt F g k)) (ε := δ / 50 * s) h.continuous
      (add_pos k0 k0) (by positivity)
    obtain ⟨M, m, flat⟩ := (plain P.sites P.countable n _ (𝓕.reindex (e := (Equiv.punitProd.{0, 0} _).symm) (𝓕.pi fun j => fixed (y j).1 (y j).2))).exists_flat
      (Θ := .Icc s k) (w := (n : ℝ)⁻¹) P.countable h.off (fun _ => ⟨Class.submoduleClass_lat source, lies_lat.2 h.source, le_rfl⟩) () (by positivity) ⟨small, le_rfl⟩
      (fun _ m => ⟨s0.trans_le m.1, m.2⟩) (fun θ m M Z a b c d e u => by
        rw [len_pencils (lies_ball ..) a b ⟨_, u⟩, ← div_eq_inv_mul]
        simp only [smul_ball_eq, twist_zero, Lin.Sub.pow_unit]
        exact (near M Z a b c d e).trans (by gcongr; exact m.1)) flat (fun _ => r0) d0 g
    exact ⟨M (), (m _).1, (m _).2.2, ⟨_, (m _).2.1⟩, double (fun _ => mul_nonneg (by linarith [g.1]) r0.le) (flat s ⟨le_rfl, small⟩)⟩
  flat {α _ _ X₀ X ρ δ k γ η} x₀ x flat r0 d0 k0 g e := by
    obtain ⟨T, t, a⟩ := exists_lies_family X
    obtain ⟨Ψ, P, d, h, -, zeros, solve⟩ := line T t
    have := h.hasLim
    obtain ⟨M, m, flat⟩ := (h.pencils P.scaled fixed zeros).exists_flat h.off solve (fun b => ⟨(x b).1, Lies.compl (a b) d, (x b).2.1.trans x₀.2.1⟩)
      (fun b => x₀.2.2.trans (x b).2.2) flat r0 d0 k0 g
    exact ⟨M, fun a => have ⟨c, lo, hi⟩ := m a; ⟨c, hi.trans (x a).2.1, (x a).2.2.trans ⟨_, lo⟩, by simpa [len_of_le lo, len_of_le hi] using e.le⟩, flat⟩

variable [HasCopies L] {Θ : Theta L} {Q : Square Θ} [Q.Crossings] [Q.HasMembers Y] {Φ : HugePrime Q W} [Φ.Bounds] {R : S.Realises Y}
  {f : SitedFieldEmbedding S.const.lin Φ.toFar.K} (N : Piece S) (fin : Y.sites.Finite) (E : Φ.toFar.Embeds R f)
include fin E

theorem Piece.finite_ground {X : S.const.lin.Sub Unit} (o : On (⋃ a, N.copy a '' S.sites) X) : Φ.finite (f X) :=
  ⟨bounded_ground E X, _, Set.finite_iUnion fun _ => (R.sites_eq ▸ fin).image _, f.on o⟩

theorem Piece.finite_kernel (g k) : Φ.finite (N.kernel Y Φ.toFar f (Dense.collisionPt Φ.toFar g k)) := by
  rw [Piece.kernel, (Dense.IsKernel.plain ..).collisionPt_eq_lower]
  refine Class.sup _ (Class.finsetSup _ fun a _ => finite_perm _ ⟨?_, _, fin, Φ.toFar.on_member ..⟩) (N.finite_ground fin E N.on_C')
  simpa only [Far.value, far_zero] using bounded_member (Φ := Φ) (Y := Y) _ _

theorem Piece.hasFrames_of_dense (h : ∀ T : Set Site, T.Countable → ∃ Ψ, ∃ P : Φ.toFar.PrimePolys Ψ, Disjoint P.sites T ∧ N.IsDense Y f P) :
    N.HasFrames Y f Φ.finite.mods :=
  hasFrames_of (fun g _ _ _ => finite_perm g) (N.finite_ground fin E N.on_C) (N.finite_kernel fin E)
    (fun T t n J => solvable t (Class.right _ ModOver.ball_zero) (by simp) (by simp)) fun T t =>
    have ⟨Ψ, P, d, h⟩ := h T t
    ⟨Ψ, P, d, h, fun _ => finite_cut P, fun _ _ k z => finite_zeros P z k, fun _ _ _ => solvable P.countable (Class.right _ (modOver_lattice P))
      (Class.right _ P.scaled.lies_lattice) (by rw [← ball_right]; gcongr; exact P.scaled.lattice_le)⟩

end RankTwoForms.Integers
