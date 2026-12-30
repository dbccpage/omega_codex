import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.CellUltrapower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.MeanGenerators

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd spare halves)

class Wild {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : Galois.SubField Ω) where
  C : Type
  [field : OpField C]
  [consts : Consts C (Op Ω)]
  [points : HasPoints C (Op Ω)]
  mem (c) : k (emb C (Op Ω) c).graph

attribute [reducible, instance] Wild.field Wild.consts
attribute [instance] Wild.points

theorem Wild.of_mem {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : Galois.SubField Ω} (W : Wild k) {x} : x ∈ (emb W.C (Op Ω)).toRingHom.range → k x.graph
  | ⟨c, e⟩ => e ▸ W.mem c

theorem exists_double (J : Site ↪ Site) : ∃ K : Site ↪ Site, (∀ s, K (even s) = even (J s)) ∧ ∀ s, K (odd s) = odd s :=
  ⟨halves.symm.toEmbedding.trans (.trans (.sumMap J (.refl _)) halves.toEmbedding), by simp [even], by simp [odd]⟩

namespace Ground
variable {B : Ground} {I C F L : Type} [OpField C] [OpField F] [OpField L] [Consts C F] [HasPoints C F] {𝒰 : Ultrafilter I} {m : ℕ}

theorem IsDiffuse.isCovered {ρ : B.seqs I →+* L} (h : B.IsDiffuse 𝒰 m ρ) : B.IsCovered 𝒰 1 m ρ := ⟨Unit, inferInstance, 1, 1, ρ, le_rfl, h, by simp, by simp⟩

variable (𝒰) in
theorem IsDiffuse.power [Countable I] {ρ : I → B.seqs I →+* L} (h : ∀ i, B.IsDiffuse (pure i) m (ρ i)) : B.IsDiffuse 𝒰 m ((UltraPower.mk 𝒰).comp (RingHom.pi ρ)) :=
  (congrArg (B.IsDiffuse · m _) (Ultrafilter.ext fun _ => .rfl : 𝒰.bind pure = 𝒰)).mp (.bind h)

variable (B) in
theorem exists_diffuse (j : C →ₒ B.E) (range : B.consts = j.toRingHom.range) (box : ℕ → B.ring →+* F) (smul : ∀ m (g : Laurent.Sym) x y, y.1 = g • x.1 → box m y = spare g • box m x)
    (const : ∀ m x c, x.1 = j c → box m x = ev (emb C F c)) (rank : ∀ m x, ‖box m x‖ = B.depth m x) : ∃ (V : Values) (ρ : ℕ → B.ring →+* Op V.L),
      (∀ m (g : Laurent.Sym) {x y}, y.1 = g • x.1 → ρ m y = spare g • ρ m x) ∧ (∀ m x, ‖ρ m x‖ = B.depth m x) ∧
        ∀ (m) {I : Type} (i : I), B.IsDiffuse (pure i) m ((ρ m).comp (B.term i)) := by
  obtain ⟨L, _, _, T, eqv, even, gen⟩ := Weak.Mean.exists_mean C F
  refine ⟨⟨lin L⟩, fun m => (toOp L).toRingHom.comp (T.comp (box m)), fun m g x y e => by simp [smul m g x y e, eqv], by simp [rank], fun m I i =>
    IsDiffuse.map (𝒰 := pure i) (m := m) (T := (toOp L).toRingHom) (ρ := (T.comp (box m)).comp (B.term i)) ⟨fun g a b e => (congrArg T (smul m g _ _ (congrFun e i))).trans (eqv ..), fun k => ?_,
      fun a => ((norm_hom T _).trans (rank ..)).trans (tendsto_nhds_unique (tendsto_pure_nhds (fun i => B.depth m (a.1 i)) i) (B.tendsto_depth m a.1)),
      fun {_ ι} _ _ a N ω p k => gen (γ := ι) (M := (a.map (B.term i)).map (box m)) (B.countable.mono Set.subset_union_left) p fun β _ A l r => ?_⟩ (isCopy _)⟩
  · obtain ⟨c, e⟩ := range.le (k i)
    exact (congrArg (Lies _ <| T ·) (const m _ c e.symm)).mpr (even c ▸ lies_ev _)
  have each u v : ∃ c : C, Lies B.rowsᶜ c ∧ ev c = A u v := by
    obtain ⟨S, sub, s, l⟩ := (l u v).exists_countable
    obtain ⟨g, e⟩ := Site.exists_extend (s.preimage TestsBoundedBy.even.injective) TestsBoundedBy.even.injective.injOn
    have o : Lies (TestsBoundedBy.even ⁻¹' S) (g⁻¹ • A u v) := (l.image _).mono (Set.image_subset_iff.2 fun _ m => by
      obtain ⟨t, -, rfl⟩ := sub m; rwa [Set.mem_preimage, g.inv_eq_iff_eq.2 (e t m).symm])
    exact ⟨_, o.mono fun t m => by simpa using sub m, (move_eq _ o e).trans (smul_inv_smul ..)⟩
  choose A' o e using each
  obtain rfl : (Matrix.of A').map ev = A := Matrix.ext e
  obtain ⟨x, z, big⟩ := k (box m) (.of fun u v => ⟨j (A' u v), range.ge ⟨_, rfl⟩⟩) (rank m) (fun _ _ => j.lies_iff.2 (o ..))
    ((Mx.rk_map (φ := j) (by simp) (.of A')).trans_le ((Mx.rk_map (φ := (ev : C →+* C)) (by simp) _).ge.trans r))
  choose y f using fun u v => show ∃ c, j c = (x u v).1 from range.le (x u v).2
  refine ⟨(Matrix.of y).map ev, ?_, big.trans_eq ?_⟩
  · rw [← Matrix.map_mul, show Matrix.of A' * Matrix.of y = 0 from Matrix.ext fun u v => j.injective (by simpa [Matrix.mul_apply, f] using congrArg (· u v |>.1) z)]; simp
  rw [Matrix.map_mul]; congr 2
  exact Matrix.ext fun u v => (const m _ _ (f u v).symm).trans (map_ev ..).symm

end Ground

end FormsAsCovers.Summit.Prime
