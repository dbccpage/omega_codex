import Gln.GaussianModel.RankTwo.Planes.Shadows.LiouvilleReductions
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Lin.Sub
variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S R : Set Site} {V : L.Div}

theorem redOn_mono {Z : (Red V).Sub ι} (h : RedOn V S Z) (l : S ⊆ R) : RedOn V R Z := Shadow.span_mono h l

theorem redOn_countable {Z : κ → (Red V).Sub ι} (h : ∀ k, RedOn V S (Z k)) : ∃ R : Set Site, R.Countable ∧ ∀ k, RedOn V R (Z k) := by
  let C : Class (Red V) := ⟨fun Z => ∃ R : Set Site, R.Countable ∧ RedOn V R Z, ⟨∅, by simp⟩,
    fun ⟨_, c, x⟩ ⟨_, d, y⟩ => ⟨_, c.union d, Class.inf _ (redOn_mono x (by simp)) (redOn_mono y (by simp))⟩,
    fun ⟨_, c, x⟩ => ⟨_, c, Class.map _ x⟩, fun ⟨_, c, x⟩ => ⟨_, c, Class.comap _ x⟩⟩
  have k {α ι : Type} [Countable α] [Finite ι] {Z : α → (Red V).Sub ι} (h : ∀ a, ∃ R : Set Site, R.Countable ∧ RedOn V R (Z a)) :
      ∃ R : Set Site, R.Countable ∧ ∀ k, RedOn V R (Z k) := by
    choose R c o using h
    exact ⟨_, Set.countable_iUnion c, fun a => redOn_mono (o a) (Set.subset_iUnion R a)⟩
  refine k fun a => h a C ⟨fun _ _ => IsSeqClosed.isClosed fun _ _ z t => ?_, fun _ _ X o => ?_⟩
  · obtain ⟨R, c, o⟩ := k z
    exact ⟨R, c, (RedOn.closed R).of_tendsto t (.of_forall o)⟩
  · obtain ⟨R, -, c, o⟩ := On.exists_countable_family fun _ : Unit => o
    exact ⟨R, c, On.redOn (o ())⟩

theorem exists_move (V : L.Div) (g : Equiv.Perm Site) :
    ∃ ψ : PartialRankEmbedding (RedOn V .univ) (Red V), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ (red V X) = red V (perm g X) := by
  let G := Σ ι : {ι : Type // Finite ι}, L.Sub ι
  have (a : G) : Finite a.1.1 := a.1.2
  let C := ((redNeutral V).restrict (inf_le_left (b := Class.equalizer (perm g).toHom (perm 1).toHom))).range
  have s : SameRanks (.id C) (fun a : G => red V a.2) fun a => red V (perm g a.2) := by
    rintro α _ a _ ⟨N, ⟨-, e⟩, rfl⟩
    have r {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rk ((red V (perm g X)).map f) = rk ((red V X).map f) := by
      by_cases p : PosDiv V
      · simp [rk_map_red p]
      · rw [rk_map_red_of_not p, rk_map_red_of_not p, ← Emb.rk_eq (perm g) (X.map f)]; congr 1; simp
    have q {ι : Type} [Finite ι] (X Y : L.Sub ι) : rk (red V (perm g X) ⊓ red V (perm g Y)) = rk (red V X ⊓ red V Y) := by
      have := r (.fst + .snd) (X.prod Y)
      simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this
      have a := rk_sup_add_inf (red V X) (red V Y)
      have b := rk_sup_add_inf (red V (perm g X)) (red V (perm g Y))
      simp only [Spec.rk_eq, Emb.rk_eq] at a b; linarith
    simpa [show perm g N = N by simpa using e] using q (.sigma fun i => (a i).2) N
  exact ⟨s.extend.restrict fun _ _ _ z => z _ ⟨Class.closed_span _ _, fun ι i X _ => Class.span_self C (fun a : G => red V a.2) ⟨⟨ι, i⟩, X⟩⟩,
    fun {ι} i X => s.extend_gen ⟨⟨ι, i⟩, X⟩⟩

def redPerm (V : L.Div) (g : Equiv.Perm Site) : PartialRankEmbedding (RedOn V .univ) (Red V) := (exists_move V g).choose

@[simp] theorem redPerm_red (g) (X : L.Sub ι) : redPerm V g (red V X) = red V (perm g X) := (exists_move V g).choose_spec X

theorem redOn_univ {Z : (Red V).Sub ι} (h : RedOn V S Z) : RedOn V .univ Z := redOn_mono h (by simp)

theorem redOn_perm (g : Equiv.Perm Site) {Z : (Red V).Sub ι} (h : RedOn V S Z) : RedOn V (g '' S) (redPerm V g Z) :=
  (h ((redPerm V g).preimage (RedOn V (g '' S))) ⟨PartialRankEmbedding.closed_preimage _ (RedOn.closed _) (RedOn.closed _), fun _ _ X o =>
    ⟨On.redOn (on_univ X), by simp only [redPerm_red]; exact On.redOn (on_image_perm.2 o)⟩⟩).2

theorem exists_redPerm {g : Equiv.Perm Site} {Z : (Red V).Sub ι} (h : RedOn V (g '' S) Z) : ∃ Y, RedOn V S Y ∧ redPerm V g Y = Z :=
  h ((redPerm V g).restrict (Q := RedOn V S) fun _ _ _ => redOn_univ).range ⟨PartialRankEmbedding.closed_range _ (RedOn.closed _), fun _ _ X o =>
    ⟨red V (perm g⁻¹ X), On.redOn (on_image_perm.1 ((perm_perm_inv g X).symm ▸ o)), (redPerm_red g _).trans (by rw [perm_perm_inv])⟩⟩

section
variable {Φ : L.Sub (κ ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) (o : On Rᶜ Φ)
include n

theorem red_packBase : packBase (red V Φ) = red V (packBase Φ) := by rw [packBase, packBase, red_comap _ (Neutral.map n), red_map _ n]

include p

theorem isPacking_red : IsPacking (red V Φ) :=
  ⟨⟨_, by rw [← red_map _ n, p.packs.map_fst, Lax.map_pow]⟩, by rw [← red_map _ n, p.target, Lax.map_top],
    by simpa [p.functional] using (red_inf_comap (V := V) .fst n Neutral.bot).symm,
    by simpa [p.injective] using (red_inf_comap (V := V) .snd n Neutral.bot).symm⟩

include o

theorem rk_pack_red {X : (Red V).Sub (ι × κ)} (x : RedOn V R X) : rk (pack (packAlong ι (red V Φ)) X) = rk X / Nat.card κ := by
  have q := (isPacking_red (V := V) p n).along ι
  rw [← q.rk_unpack, q.unpack_pack, red_packBase n, rk_inf_pow_red x (Class.packBase _ o), p.rk_base, div_eq_mul_inv]

theorem pack_left_red {Y : (Red V).Sub ι} (y : RedOn V R Y) : pack (packAlong ι (red V Φ)) (Y.left κ) = Y := by
  have := p.nonempty
  have q := isPacking_red (V := V) p n
  have e : (Y.tens (red V Φ)).map (Mat.snd.right ι) = Y.left Unit := by
    refine eq_of_le_of_rk_le (map_le_iff.2 fun z m => by simpa using fun k => (mem_tens.1 m).1 (.inr k)) ?_
    have a := rk_exact (Mat.snd.right ι) (Y.tens (red V Φ))
    rw [tens_inf_ker_right, q.injective, rk_tens_red y o, ← rk_exact .snd Φ, p.injective, p.target] at a
    simpa using a.ge
  refine (eq_of_le_of_rk_le (fun y m => ?_) (by rw [rk_pack_red p n o (Class.left _ y)]; simp [Nat.card_pos.ne'])).symm
  obtain ⟨z, m, e⟩ := mem_map.1 (e.ge (show (fun p => y p.1) ∈ Y.left Unit by simpa))
  rw [mem_tens] at m
  refine mem_pack.2 ⟨fun p => z (p.1, .inl p.2), mem_left.2 fun i => m.1 (.inl i), mem_packAlong.2 fun k => ?_⟩
  convert m.2 k using 1
  ext (i | i)
  · rfl
  · simpa using (congrFun e (k, i)).symm

theorem red_pack {X : L.Sub (ι × κ)} (x : On R X) : red V (pack (packAlong ι Φ) X) = pack (packAlong ι (red V Φ)) (red V X) := by
  have q := p.along ι
  have e : red V (packAlong ι Φ) = packAlong ι (red V Φ) :=
    ((redNeutral V).map_inter fun _ => Neutral.comap n).trans (congrArg _ (funext fun _ => red_comap _ n))
  rw [← q.pack_inf_base, ← ((isPacking_red p n).along ι).pack_inf_base, red_packBase n, ← red_inf_pow (On.indep_compl x o).base, ← e]
  have k {K : Lin} (Ψ : K.Sub (ι × κ ⊕ ι)) (X) : pack Ψ X = Ψ.relImage X := by rw [pack, inf_comm, relImage]
  rw [k, k]
  refine red_relImage (Class.packAlong _ n) (fun z m => ?_) (q.map_fst ▸ inf_le_right)
  rw [(q.zero_iff (x := z) (y := 0) (by simpa using m)).2 rfl]; exact zero_mem _

end
end RankTwoForms.Planes.Letters
