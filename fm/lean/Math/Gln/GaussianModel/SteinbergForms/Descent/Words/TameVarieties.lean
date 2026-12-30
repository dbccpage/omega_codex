import Gln.GaussianModel.SteinbergForms.Descent.Words.Defs
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums
import Gln.GaussianModel.SteinbergForms.Variety.Dense
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset
variable {Ω Ω' K : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor K] [Complete K] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {T T' : Frame Ω G P}

theorem Variety.Var.tendsto_box (v : S.Var) (a : T ∈ v.frames) (b : T' ∈ v.frames) {X} (c : v.const X) (A B) :
    Tendsto (fun y => rk (X ⊓ T.box T' y A B)) S.generic (𝓝 (rk (X ⊓ T.box T' v.pt A B))) := by
  let σ : Mat (Bool × Unit) Unit := .pull (true, ·) + .pull (false, ·)
  let E := (T.space ⊓ T'.space).pow (Bool × Unit); let Z := Frame.block (cond · T T') (cond · A B)
  have e (y) : (Z y ⊓ E).map σ = T.box T' y A B := by
    ext x; simp only [Frame.box, Lin.Sub.mem_sup, Lin.Sub.mem_map, Lin.Sub.mem_inf, Z, E, Frame.block, Lin.Sub.mem_pi, Lin.Sub.mem_pow]
    refine ⟨fun ⟨z, ⟨p, q⟩, e⟩ => ⟨_, ⟨p true, (q (true, ())).2⟩, _, ⟨(q (false, ())).1, p false⟩, by simpa [σ] using e⟩, fun ⟨s, p, t, q, e⟩ =>
      ⟨fun i => cond i.1 s t (), ⟨Bool.rec q.2 p.1, ?_⟩, by simpa [σ] using e⟩⟩
    rintro ⟨_ | _, _⟩; exacts [⟨q.1, T'.K_le _ _ q.2⟩, ⟨T.K_le _ _ p.1, p.2⟩]
  have k (y) : rk (X ⊓ T.box T' y A B) = exc (Z y) (E ⊓ .comap σ ⊥) - exc (Z y) (E ⊓ X.comap σ) := by
    have := rk_exact σ (Z y ⊓ E ⊓ X.comap σ)
    rw [Lin.Sub.map_inf_comap, e, inf_assoc, ← Lin.Sub.comap_inf, inf_bot_eq, inf_comm _ X] at this
    simp only [excess_eq_rank_sub_rank_inf₂, ← inf_assoc]; linarith
  have l {X : Ω.Sub Unit} (c : v.const X) := v.generic Bool (cond · T T') (cond · A B) (E ⊓ X.comap σ) (Bool.rec b a)
    (Class.inf _ (Class.pow _ (Class.inf _ (v.const_space a) (v.const_space b))) (Class.comap _ c))
  simp only [k]; exact (l (Class.bot _)).sub (l c)

theorem Functions.Framed.tame [IsRich Ω] [IsRich K] {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions G Φ K Ω} (𝓜 : 𝓕.Framed) : 𝓜.v.toGround.Tame := by
  intro T T' ψ a b d f f' C closed h
  obtain ⟨I, 𝒰, x, e⟩ := 𝓕.enough
  have old {X : Ω.Sub Unit} : 𝓜.v.const X ↔ ∃ Y, 𝓕.const Y = X := 𝓜.const_eq ▸ exists_congr fun _ => and_iff_right trivial
  replace e (X : K.Sub Unit) : x (𝓕.const X) = ulim 𝒰 fun _ => X := congr($e X)
  obtain ⟨D, eD⟩ := old.1 (𝓜.v.const_D a b d f f')
  obtain ⟨E, eE⟩ := old.1 (Class.inf _ (𝓜.v.const_space a) (𝓜.v.const_space b))
  have cE : C (𝓕.const E) := eE ▸ C.inf (h _ (𝓜.v.const_space a) (.inl T.on_space)) (h _ (𝓜.v.const_space b) (.inr T'.on_space))
  have lD : D ≤ E := 𝓕.const.le_iff.1 (eD ▸ eE ▸ inf_le_left)
  have copy {X : Ω.Sub Unit} (o : On T.sites X ∨ On T'.sites X) : ∃ Y : I → K.Sub Unit, HasLim Y ∧ (∀ i, C (𝓕.const (Y i))) ∧ ulim 𝒰 Y = x X := by
    obtain o | o := o <;> refine (exists_ultralimit_on (x.on o)).imp fun Y k => ⟨k.1, fun i => h _ (old.2 ⟨_, rfl⟩) ?_, k.2.2⟩ 
    all_goals simp [k.2.1]
  refine (closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨s, near⟩ := Minors.Modules.exists_small_boxes d ψ univ_mem (show 0 < ε / 4 by positivity)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (#s + ε / 4)
  let φ (X : {X : K.Sub Unit // C (𝓕.const X) ∧ X ≤ E}) := rk X.1 + exc D X.1 / (ε / 4)
  have bdd : BddBelow (Set.range φ) := ⟨0, Set.forall_mem_range.2 fun X => add_nonneg (rk_nonneg _) (div_nonneg (exc_nonneg ..) (by positivity))⟩
  have : Nonempty {X : K.Sub Unit // C (𝓕.const X) ∧ X ≤ E} := ⟨E, cE, le_rfl⟩
  obtain ⟨⟨X, cX, lX⟩, min⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ X, φ X) δ0)
  replace min (Y) := min.le.trans (add_le_add_left (ciInf_le bdd Y) δ)
  have box {A B} (i : InGraphs ψ A B) (y) : exc (𝓕.const X) (T.box T' y A B) ≤ δ := by
    refine le_trans (b := exc (𝓕.const X) (T.box T' 𝓜.v.pt A B)) ?_ ?_
    · rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (le_of_forall_pos_le_add fun _ p =>
        le_of_tendsto (𝓜.v.tendsto_box a b (old.2 ⟨_, rfl⟩) A B) (Variety.eventually_rk_inf_box f.toWide f'.toWide d i _ y p)) _
    obtain ⟨Y₁, _, c₁, e₁⟩ := copy (.inl (T.on_K 𝓜.v.pt A)); obtain ⟨Y₂, _, c₂, e₂⟩ := copy (.inr T'.on_space)
    obtain ⟨Y₃, _, c₃, e₃⟩ := copy (.inl T.on_space); obtain ⟨Y₄, _, c₄, e₄⟩ := copy (.inr (T'.on_K 𝓜.v.pt B))
    have lim (Z) : Tendsto (fun i => exc Z (Y₁ i ⊓ Y₂ i ⊔ Y₃ i ⊓ Y₄ i)) 𝒰 (𝓝 (exc (𝓕.const Z) (T.box T' 𝓜.v.pt A B))) := by
      rw [← x.excess_hom_eq, e]; simpa [Frame.box, e₁, e₂, e₃, e₄] using tendsto_exc_ultralimit 𝒰 (fun _ => Z) fun i => Y₁ i ⊓ Y₂ i ⊔ Y₃ i ⊓ Y₄ i
    refine (le_of_tendsto_of_tendsto' (lim X) (((lim D).div_const (ε / 4)).add_const δ) fun i => ?_).trans 
      (by rw [eD, excess_eq_zero₂.2 (Frame.D_le_box (i := i) ..)]; simp)
    have k := min ⟨X ⊓ (Y₁ i ⊓ Y₂ i ⊔ Y₃ i ⊓ Y₄ i), by simpa using C.inf cX (C.sup (C.inf (c₁ i) (c₂ i)) (C.inf (c₃ i) (c₄ i))), inf_le_left.trans lX⟩
    dsimp only [φ] at k; grw [excess_inf_le₂, add_div] at k; rw [excess_eq_rank_sub_rank_inf₂ X]; linarith
  refine ⟨_, cX, ?_⟩
  have one : exc D X ≤ (1 + δ) * (ε / 4) := (div_le_iff₀ (by positivity)).1 <| by
    have k := min ⟨E, cE, le_rfl⟩; simp only [φ, excess_eq_zero₂.2 lD, zero_div] at k; linarith [rk_nonneg X, rk_le_one E]
  have two : exc (𝓕.const X) (T.space ⊓ T'.space ⊓ s.inf fun p => T.box T' p.1.1 p.1.2.1 p.1.2.2) ≤ #s * δ := by
    classical
    clear near small; induction s using Finset.induction_on with
    | empty => simp [← eE, excess_eq_zero₂.2 lX]
    | insert p s n i => grw [inf_insert, inf_left_comm, excess_inf_le₂, i, box p.2.1, card_insert_of_notMem n]; push_cast; linarith
  grw [dist_eq_excess_add_excess, excess_triangle₄ (𝓕.const X) _ (T.D T' ψ), two, near, ← eD, Emb.excess_hom_eq, one]; linarith

theorem Variety.Ground.Tame.image (t : F.Tame) (f : F.Hom F') (b : S'.bound = S.bound) (n : S'.nhd = S.nhd) : 
    F'.frames ⊆ f.frame '' F.frames → F'.Tame := by
  rintro sub _ _ ψ p q d x y C closed h
  obtain ⟨T, m, rfl⟩ := sub p; obtain ⟨U, k, rfl⟩ := sub q
  have fit {T} (m : T ∈ F.frames) (a : S'.Fits (f.frame T) ψ) : S.Fits T ψ := ⟨F.subset m, n ▸ a.small, by simpa [b, f.width_eq m] using a.wide⟩
  rw [f.sites_eq m, f.sites_eq k] at d
  rw [← Scaling.one_app ψ, ← f.map_D m k d (fit m x) (fit k y)]
  let D : Class Ω :=
    { Mem X := F.const X ∧ C (f.emb X)
      top := ⟨Class.top _, by simp⟩
      inf a b := ⟨Class.inf _ a.1 b.1, by rw [f.emb.map_inf a.1 b.1]; exact C.inf a.2 b.2⟩
      map a := ⟨Class.map _ a.1, by rw [f.emb.map_map _ a.1]; exact C.map a.2⟩
      comap a := ⟨Class.comap _ a.1, by rw [f.emb.map_comap _ a.1]; exact C.comap a.2⟩ }
  refine (t m k d (fit m x) (fit k y) D (fun ι _ => (f.emb.continuousOn (ι := ι)).preimage_isClosed_of_isClosed (F.const.closed ι) (closed ι))
    fun X c o => ⟨c, h _ (f.const c) ?_⟩).2
  rw [f.sites_eq m, f.sites_eq k]; exact o.imp (f.emb.on c) (f.emb.on c)

end SteinbergForms
