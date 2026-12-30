import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubquotientRank

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Finset Robustness.Ranks Robustness.Values

section

variable {C : Type*} [Category C] [Abelian C] {S M M' : C}

def Within (S M : C) : Prop := ∃ (Z : C) (u : Z ⟶ M) (v : Z ⟶ S), Mono u ∧ Epi v

theorem Within.epi (f : M' ⟶ M) [Epi f] : Within S M → Within S M' := fun ⟨_, u, v, _, _⟩ => ⟨_, pullback.fst f u, pullback.snd f u ≫ v, inferInstance, inferInstance⟩

theorem exists_split (T : ShortComplex C) (S : C) : ∃ (W : C) (w : W ⟶ S), T.Exact → Within S T.X₂ → Within (Abelian.image w) T.X₁ ∧ Within (cokernel w) T.X₃ := by
  by_cases h : Within S T.X₂; swap; exact ⟨S, 0, fun _ k => (h k).elim⟩
  obtain ⟨Z, u, v, _, _⟩ := h
  refine ⟨_, kernel.ι (u ≫ T.g) ≫ v, fun e _ => ⟨?_, _, Abelian.factorThruCoimage (u ≫ T.g), cokernel.desc _ (v ≫ cokernel.π _) (by rw [← Category.assoc, cokernel.condition]),
    inferInstance, inferInstance⟩⟩
  have := e.epi_kernelLift
  exact .epi (kernel.lift T.g T.f T.zero) ⟨_, kernel.lift _ (kernel.ι (u ≫ T.g) ≫ u) (by simp), Abelian.factorThruImage _, inferInstance, inferInstance⟩

structure IsTame (𝒯 : C → Prop) : Prop where
  sub {S M : C} (f : S ⟶ M) [Mono f] : 𝒯 M → 𝒯 S
  quot {S M : C} (f : M ⟶ S) [Epi f] : 𝒯 M → 𝒯 S
  sum {S M : C} : 𝒯 S → 𝒯 M → 𝒯 (S ⊞ M)

end

variable {ι : Type} {𝒰 : Ultrafilter ι} {r N K : ℕ} {L : ι → Stage r} {σ : (∀ i, (L i).Mod) → ℝ} {M M' S : ∀ i, (L i).Mod} {𝒯 : ∀ i, (L i).Mod → Prop}

variable (𝒰 N) in
structure IsRankOn (𝒯 : ∀ i, (L i).Mod → Prop) (σ : (∀ i, (L i).Mod) → ℝ) : Prop where
  ext {W S : ∀ i, (L i).Mod} (w : ∀ i, W i ⟶ S i) : (∀ i, 𝒯 i (S i)) → IsFit 𝒰 N S → σ S ≤ σ (Abelian.image <| w ·) + σ (cokernel <| w ·)
  sum {M S : ∀ i, (L i).Mod} : (∀ i, 𝒯 i (M i)) → (∀ i, 𝒯 i (S i)) → IsFit 𝒰 N M → IsFit 𝒰 N S → σ (fun i => M i ⊞ S i) = σ M + σ S
  near {M S : ∀ i, (L i).Mod} {η : ℝ} (f : ∀ i, M i ⟶ S i) : (∀ i, 𝒯 i (M i)) → (∀ i, 𝒯 i (S i)) → IsFit 𝒰 N M → IsFit 𝒰 N S →
    (∀ᶠ i in 𝒰, ∑ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ η) → |σ M - σ S| ≤ N * η

variable (𝒰 N M) in
noncomputable def mass : ℝ := limUnder 𝒰 fun i => ∑ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h))

theorem tendsto_mass : IsFit 𝒰 N M → Tendsto (fun i => ∑ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h))) 𝒰 (𝓝 (mass 𝒰 N M)) := fun ⟨m, h⟩ =>
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := 0) (b := ∑ _ ∈ Icc 1 N, m)).ultrafilter_le_nhds (𝒰.map fun i => ∑ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h)))
    (le_principal_iff.2 (h.mono fun _ k => ⟨sum_nonneg fun _ _ => len_nonneg _, sum_le_sum (k · · |>.1)⟩))).imp fun _ => And.right

theorem Within.len_le {l : Stage r} {S M : l.Mod} (h : Within S M) (a) : len (S.obj a) ≤ len (M.obj a) :=
  let ⟨_, u, v, _, _⟩ := h; (len_le_of_epi (v.app a)).trans (len_le_of_mono (u.app a))

variable (unit : ∀ i, (L i).κ.unit = ∅)
include unit

theorem isFit_within (u : IsFit 𝒰 N M) (h : ∀ᶠ i in 𝒰, Within (S i) (M i)) : IsFit 𝒰 N S :=
  u.imp fun _ u => (u.and h).mono fun i k n m => ⟨(k.2.len_le _).trans (k.1 n m).1, fun _ m => (unit i ▸ m).elim⟩

namespace IsRankOn

variable (h : IsRankOn 𝒰 N 𝒯 σ) (tame : ∀ i, IsTame (𝒯 i))
include h

omit unit in
theorem abs_le (f : ∀ i, M i ⟶ S i) (x : ∀ i, 𝒯 i (M i)) (y : ∀ i, 𝒯 i (S i)) (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N S) (w : IsFit 𝒰 N M')
    (e : ∀ᶠ i in 𝒰, ∀ a, rank ((f i).app a) = len ((M' i).obj a)) : |σ M - σ S| ≤ N * (mass 𝒰 N M + mass 𝒰 N S - 2 * mass 𝒰 N M') :=
  ge_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _) <| eventually_nhdsWithin_of_forall (s := Set.Ioi _) fun η l => h.near f x y u v <|
    ((((tendsto_mass u).add (tendsto_mass v)).sub ((tendsto_mass w).const_mul 2)).eventually_le_const l).mp <| e.mono fun i e l => by
      simpa only [isoError_eq, e, sum_sub_distrib, sum_add_distrib, mul_sum] using! l

include tame

theorem bound (x : ∀ i, 𝒯 i (M i)) (u : IsFit 𝒰 N M) : |σ M| ≤ N * mass 𝒰 N M := by
  have v : IsFit 𝒰 N fun i => M i ⊞ M i := isFit_of_le unit u u fun _ _ => (len_sum ..).le
  have := h.abs_le (fun _ => biprod.fst) (fun i => (tame i).sum (x i) (x i)) x v u u (.of_forall fun _ _ => rank_of_epi _)
  rw [h.sum x x u u, add_sub_cancel_right, tendsto_nhds_unique (tendsto_mass v) (by simpa only [len_sum, sum_add_distrib] using (tendsto_mass u).add (tendsto_mass u))] at this
  linarith

theorem mono (x : ∀ i, 𝒯 i (M i)) (y : ∀ i, 𝒯 i (S i)) (u : IsFit 𝒰 N M) (l : ∀ᶠ i in 𝒰, Within (S i) (M i)) : σ S + N * mass 𝒰 N S ≤ σ M + N * mass 𝒰 N M := by
  have each i : ∃ (Z : _) (u : Z ⟶ M i) (v : Z ⟶ S i), Mono u ∧ (Within (S i) (M i) → Epi v) :=
    (em (Within (S i) (M i))).elim (fun ⟨_, u, v, a, b⟩ => ⟨_, u, v, a, fun _ => b⟩) fun n => ⟨_, 𝟙 _, 0, inferInstance, (n · |>.elim)⟩
  choose Z f g _ e using each
  have z i := (tame i).sub (f i) (x i)
  have v := isFit_within unit u l
  have w : IsFit 𝒰 N Z := isFit_within unit u (.of_forall fun i => ⟨_, f i, 𝟙 _, inferInstance, inferInstance⟩)
  linarith [le_of_abs_le (h.abs_le f z x w u w (.of_forall fun _ _ => rank_of_mono _)), neg_le_of_abs_le (h.abs_le g z y w v v (l.mono fun i k _ => have := e i k; rank_of_epi _))]

theorem exists_rank (le : 3 * N ≤ K) : ∃ τ, IsRank 𝒰 (L := L) K τ ∧ ∀ M, (∀ i, 𝒯 i (M i)) → IsFit 𝒰 N M → τ M = σ M := by
  let A (M : ∀ i, (L i).Mod) := {S : ∀ i, (L i).Mod // (∀ i, 𝒯 i (S i)) ∧ ∀ᶠ i in 𝒰, Within (S i) (M i)}
  let ρ M := ⨆ S : A M, σ S.1 + N * mass 𝒰 N S.1
  have each {M} (u : IsFit 𝒰 N M) (S : A M) : σ S.1 + N * mass 𝒰 N S.1 ∈ Set.Icc 0 (2 * N * mass 𝒰 N M) := by
    have v := isFit_within unit u S.2.2
    have := _root_.abs_le.1 (h.bound unit tame S.2.1 v)
    exact ⟨by linarith, by grw [← le_of_tendsto_of_tendsto (tendsto_mass v) (tendsto_mass u) (S.2.2.mono fun _ k => sum_le_sum fun _ _ => k.len_le _)]; linarith⟩
  have low {M} (u : IsFit 𝒰 N M) (S : A M) : σ S.1 + N * mass 𝒰 N S.1 ≤ ρ M := le_ciSup ⟨_, Set.forall_mem_range.2 (each u · |>.2)⟩ S
  have pos {M} (u : IsFit 𝒰 N M) : 0 ≤ ρ M := Real.iSup_nonneg (each u · |>.1)
  have heavy {M : ∀ i, (L i).Mod} (u : IsFit 𝒰 N M) : 0 ≤ mass 𝒰 N M := ge_of_tendsto' (tendsto_mass u) fun _ => sum_nonneg fun _ _ => len_nonneg _
  have high {M} (u : IsFit 𝒰 N M) : ρ M ≤ 2 * N * mass 𝒰 N M := Real.iSup_le (each u · |>.2) (by have := heavy u; positivity)
  have add {M M' S : ∀ i, (L i).Mod} (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N M') (w : IsFit 𝒰 N S) (e : ∀ᶠ i in 𝒰, ∀ a, len ((S i).obj a) = len ((M i).obj a) + len ((M' i).obj a)) :
      mass 𝒰 N S = mass 𝒰 N M + mass 𝒰 N M' :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_mass w) ((tendsto_mass u).add (tendsto_mass v)) (e.mono fun _ e => by simp only [e, sum_add_distrib])
  have ext (T : ∀ i, ShortComplex (L i).Mod) (e : ∀ᶠ i in 𝒰, (T i).Exact) (u : IsFit 𝒰 N (T · |>.X₁)) (v : IsFit 𝒰 N (T · |>.X₂)) (w : IsFit 𝒰 N (T · |>.X₃)) :
      ρ (T · |>.X₂) ≤ ρ (T · |>.X₁) + ρ (T · |>.X₃) := Real.iSup_le (fun ⟨S, x, l⟩ => by
    choose W f k using fun i => exists_split (T i) (S i)
    obtain ⟨a, b⟩ := eventually_and.1 ((e.and l).mono fun i m => k i m.1 m.2)
    replace v := isFit_within unit v l
    grw [← low u ⟨_, fun i => (tame i).sub (Abelian.image.ι (f i)) (x i), a⟩, ← low w ⟨_, fun i => (tame i).quot (cokernel.π (f i)) (x i), b⟩]
    dsimp only
    grw [h.ext f x v, add (isFit_within unit u a) (isFit_within unit w b) v (.of_forall fun i => len_short (shortExact_kernel (cokernel.π (f i))))]
    linarith) (add_nonneg (pos u) (pos w))
  have less {M : ∀ i, (L i).Mod} (u : IsFit 𝒰 K M) : IsFit 𝒰 N M := u.imp fun _ u => u.mono fun _ k n m => k n (Icc_subset_Icc_right (by omega) m)
  refine ⟨fun M => ρ M - N * mass 𝒰 N M, ⟨fun {T} e v w => ?_, fun {M M'} u v => ?_, fun {M M' η} f u v l => ?_⟩, fun M x u => sub_eq_of_eq_add (le_antisymm ?_ ?_)⟩
  · have u : IsFit 𝒰 N (T · |>.X₁) := isFit_within unit (less v) (e.mono fun i e => ⟨_, (T i).f, 𝟙 _, e.mono_f, inferInstance⟩)
    rw [add u (less w) (less v) (e.mono fun _ => len_short)]
    linarith [ext T (e.mono fun _ e => e.exact) u (less v) (less w)]
  · replace u := less u; replace v := less v
    have fit {M M' : ∀ i, (L i).Mod} u v : IsFit 𝒰 N fun i => M i ⊞ M' i := isFit_of_le unit (M := M) (M' := M') u v fun _ _ => (len_sum ..).le
    have : ρ M + ρ M' ≤ ρ fun i => M i ⊞ M' i := by
      obtain ⟨S, t⟩ | n := em (∃ S : ∀ i, (L i).Mod, ∀ i, 𝒯 i (S i)); swap
      · have _ M : IsEmpty (A M) := ⟨fun S => n ⟨S.1, S.2.1⟩⟩; simp [ρ]
      have _ M : Nonempty (A M) := ⟨fun i => kernel (𝟙 (S i)), fun i => (tame i).sub (kernel.ι _) (t i), .of_forall fun i => ⟨_, 0, 𝟙 _, (isZero_kernel_of_mono _).mono _, inferInstance⟩⟩
      refine ciSup_add_ciSup_le fun ⟨S, x, a⟩ ⟨S', y, b⟩ => le_trans ?_ (low (fit u v) ⟨fun i => S i ⊞ S' i, fun i => (tame i).sum (x i) (y i),
        (a.and b).mono fun _ ⟨⟨_, f, g, _, _⟩, _, f', g', _, _⟩ => ⟨_, biprod.map f f', biprod.map g g', inferInstance, inferInstance⟩⟩)
      replace u := isFit_within unit u a; replace v := isFit_within unit v b
      dsimp only
      rw [h.sum x y u v, add u v (fit u v) (.of_forall fun _ _ => len_sum ..)]; linarith
    rw [add u v (fit u v) (.of_forall fun _ _ => len_sum ..)]
    linarith [ext _ (.of_forall fun i => (ShortComplex.Splitting.ofHasBinaryBiproduct (M i) (M' i)).exact) u (fit u v) v]
  · replace u := less u; replace v := less v
    have a : IsFit 𝒰 N (kernel <| f ·) := isFit_within unit u (.of_forall fun _ => ⟨_, kernel.ι _, 𝟙 _, inferInstance, inferInstance⟩)
    have b : IsFit 𝒰 N (cokernel <| f ·) := isFit_within unit v (.of_forall fun _ => ⟨_, 𝟙 _, cokernel.π _, inferInstance, inferInstance⟩)
    have x i a : len ((kernel (f i)).obj a) = len ((M i).obj a) - rank ((f i).app a) := eq_sub_of_add_eq <| .symm <|
      (len_short (T := .mk _ _ (cokernel.condition (kernel.ι (f i)))) ⟨ShortComplex.exact_cokernel _⟩ a).trans <| congrArg _
        (rank_eq_len ((Abelian.coimage.π (f i)).app a) ((Abelian.factorThruCoimage (f i)).app a) (GrMod.congr_app (Abelian.coimage.fac _) a)).symm
    have y i a : len ((cokernel (f i)).obj a) = len ((M' i).obj a) - rank ((f i).app a) := eq_sub_of_add_eq' <| .symm <| (len_short (shortExact_kernel (cokernel.π (f i))) a).trans <|
      congrArg (· + _) (rank_eq_len ((Abelian.factorThruImage (f i)).app a) ((Abelian.image.ι (f i)).app a) (GrMod.congr_app (Abelian.image.fac _) a)).symm
    have sum := le_of_tendsto ((tendsto_mass a).add (tendsto_mass b)) (l.mono fun i l => le_trans (le_of_eq (by rw [← sum_add_distrib]; congr! 1; rw [x, y, isoError_eq]; ring))
      ((sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (show N ≤ K by omega)) fun _ _ _ => isoError_nonneg _).trans l))
    have eq := tendsto_nhds_unique ((tendsto_mass u).sub (tendsto_mass a)) (((tendsto_mass v).sub (tendsto_mass b)).congr fun i => by simp [x, y])
    have x := (ext _ (.of_forall fun i => ShortComplex.exact_kernel (f i)) a u v).trans (add_le_add (high a) le_rfl)
    have y := (ext _ (.of_forall fun i => ShortComplex.exact_cokernel (f i)) u v b).trans (add_le_add le_rfl (high b))
    replace a := heavy a; replace b := heavy b
    grw [← sum, ← le, _root_.abs_le]; push_cast
    constructor <;> nlinarith only [x, y, eq, a, b, N.cast_nonneg (α := ℝ)]
  · exact Real.iSup_le (fun S => h.mono unit tame x S.2.1 u S.2.2) (by linarith [neg_le_of_abs_le (h.bound unit tame x u)])
  · exact low u ⟨M, x, .of_forall fun _ => ⟨_, 𝟙 _, 𝟙 _, inferInstance, inferInstance⟩⟩

end IsRankOn

omit unit in
theorem isRankOn_map {r'} {L' : ι → Stage r'} {σ} (h : IsRank 𝒰 (L := L') N σ) (unit : ∀ i, (L' i).κ.unit = ∅) (tame : ∀ i, IsTame (𝒯 i)) (Φ : ∀ i, (L i).Mod ⥤ (L' i).Mod)
    [∀ i, (Φ i).Additive] (π : ∀ i, (L' i).G →+ (L i).G) {w : ∀ i, (L' i).G → ℝ} (mid : ∀ i, π i (L' i).h = (L i).h) (one : ∀ i a, w i a ≤ 1)
    (eq : ∀ i {M S} (f : M ⟶ S), 𝒯 i M → 𝒯 i S → ∀ a, rank (((Φ i).map f).app a) = w i a * rank (f.app (π i a))) : IsRankOn 𝒰 N 𝒯 fun M => σ fun i => (Φ i).obj (M i) := by
  have size {i M} (t : 𝒯 i M) a : len (((Φ i).obj M).obj a) = w i a * len (M.obj (π i a)) := by simpa only [rank_of_mono] using eq i (𝟙 M) t t a
  have fit {M : ∀ i, (L i).Mod} (t : ∀ i, 𝒯 i (M i)) (u : IsFit 𝒰 N M) : IsFit 𝒰 N fun i => (Φ i).obj (M i) := u.imp fun _ u => u.mono fun i k n m =>
    ⟨by rw [size (t i), map_nsmul, mid]; exact (mul_le_of_le_one_left (len_nonneg _) (one ..)).trans (k n m).1, fun _ m => (unit i ▸ m).elim⟩
  refine ⟨fun {_ S} f t u => ?_, fun {M S} x y u v => ?_, fun f x y u v l => h.near (fun i => (Φ i).map (f i)) (fit x u) (fit y v) (l.mono fun i => le_trans (sum_le_sum fun n _ => ?_))⟩
  · have x i := (tame i).sub (Abelian.image.ι (f i)) (t i); have y i := (tame i).quot (cokernel.π (f i)) (t i)
    exact rank_le_add h unit (fun i => (Φ i).map (Abelian.image.ι (f i))) (fun i => (Φ i).map (cokernel.π (f i))) (fun i => by rw [← Functor.map_comp, kernel.condition, Functor.map_zero]) (fit t u)
      (fun i a => by rw [eq _ _ (x i) (t i), size (x i), rank_of_mono]) (fun i a => by rw [eq _ _ (t i) (y i), size (y i), rank_of_epi])
      fun i a => by rw [size (t i), size (x i), size (y i), ← mul_add]; exact congrArg _ (len_short (shortExact_kernel (cokernel.π (f i))) _)
  · have _ i := preservesBinaryBiproducts_of_preservesBiproducts (Φ i)
    let e i := (Φ i).mapBiprod (M i) (S i)
    rw [← h.sum (fit x u) (fit y v)]
    exact rank_congr h (e · |>.hom) (isFit_of_le unit (fit x u) (fit y v) fun i a => (len_le_of_mono ((e i).hom.app a)).trans (len_sum ..).le)
      (isFit_of_le unit (fit x u) (fit y v) fun _ _ => (len_sum ..).le) (.of_forall fun i n _ => by
        linarith [isoError_eq ((e i).hom.app (n • (L' i).h)), rank_of_mono ((e i).hom.app (n • (L' i).h)), rank_of_epi ((e i).hom.app (n • (L' i).h))])
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (isoError_nonneg _) (one i (n • (L' i).h)))
  rw [isoError_eq, isoError_eq, eq _ _ (x i) (y i), size (x i), size (y i), map_nsmul, mid]; ring

end FormsAsCovers.Summit.Prime.StrongRankDescent
