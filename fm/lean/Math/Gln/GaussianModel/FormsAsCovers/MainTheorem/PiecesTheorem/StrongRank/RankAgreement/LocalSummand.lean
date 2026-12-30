import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.DeepFibres

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory RamanujanBound Filter Finset Robustness.Ranks
variable {ι : Type} {r N K : ℕ} [NeZero r] {𝒰 : Ultrafilter ι} {L : ι → Stage r} {M M' : Weak N 𝒰 L} {η : ℝ}

theorem IsNear.less {l : Stage r} {V : l.Mod} {Q : l.Cx} (k : IsNear l.κ l.h N V Q η) (le : K ≤ N) : IsNear l.κ l.h K V Q η :=
  ⟨k.has, let ⟨Z, u, v, e⟩ := k.roof; ⟨Z, u, v, fun n m => e n (Icc_subset_Icc_right le m)⟩, fun n m => k.irreg n (Icc_subset_Icc_right le m)⟩

theorem Weak.FiniteModuleReading.less {J} (ρ : M.FiniteModuleReading J) (le : K ≤ J) {X Y} (x : M.Steady X) (y : M.Steady Y) (pos : 0 < η) (reg : M.KoszulHomologyLE Y X η) : ∃ Q : ∀ i, (L i).Cx, IsDeep 𝒰 Q ∧
    ∀ᶠ i in 𝒰, Casts ((Y i).mod (X i)) ((Transport.Frame.rowModuleFunctor _ _).obj (ρ.mod Y X i)) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (ρ.mod Y X i) (Q i) (N * η) :=
  (ρ.rounds x y pos reg).imp fun _ => .imp_right fun k => k.mono fun i k =>
    have sub : window (L i).κ (L i).h K ⊆ window (L i).κ (L i).h J := fun _ => .imp fun _ => .imp_left (Icc_subset_Icc_right le ·)
    ⟨⟨(k.1.finite <| sub ·), k.1.near.elim fun f e => ⟨f.mono sub, fun n m => e n (Icc_subset_Icc_right le m)⟩⟩, k.2.less le⟩

theorem Weak.FiniteModuleReading.compare {σ J J'} (rank : IsRank 𝒰 K σ) (ρ : M.FiniteModuleReading J) (ρ' : M'.FiniteModuleReading J') (le : K ≤ J) (le' : K ≤ J')
    {X Y X' Y'} (x : M.Steady X ∧ M.Steady Y ∧ M.KoszulHomologyLE Y X η)
    (y : M'.Steady X' ∧ M'.Steady Y' ∧ M'.KoszulHomologyLE Y' X' η) (pos : 0 < η)
    (iso : ∀ᶠ i in 𝒰, ∃ g : Shadow ((Y i).mod (X i)) ((Y' i).mod (X' i)) (window (L i).κ (L i).h K), ∀ a, IsIso (g.app a)) :
    |σ (ρ.mod Y X) - σ (ρ'.mod Y' X')| ≤ 2 * K ^ 2 * N * η := by
  have fit {M : Weak N 𝒰 L} {J} (ρ : M.FiniteModuleReading J) (le : K ≤ J) {X Y} (x : M.Steady X ∧ M.Steady Y ∧ M.KoszulHomologyLE Y X η) : IsFit 𝒰 K (ρ.mod Y X) := by
    obtain ⟨Q, deep, near⟩ := ρ.less le x.1 x.2.1 pos x.2.2
    obtain ⟨m, bound⟩ := (deep.isFit K).1
    refine ⟨m + 2 * (N * η), (near.and bound).mono fun i h n o => ?_⟩
    obtain ⟨Z, u, v, k⟩ := h.1.2.roof
    obtain ⟨inv, x, y⟩ := k n o
    rw [isoError_eq] at x y
    exact ⟨by linarith [(h.2 n o).1, rank_le_src (u.app (n • (L i).h)), rank_le_tgt (v.app (n • (L i).h))], inv.2.1⟩
  obtain ⟨⟨_, -, p⟩, ⟨_, -, q⟩, ⟨m, a⟩, _, b⟩ := And.intro (ρ.less le x.1 x.2.1 pos x.2.2) (And.intro (ρ'.less le' y.1 y.2.1 pos y.2.2) (And.intro (fit ρ le x) (fit ρ' le' y)))
  have roof : ∀ᶠ i in 𝒰, NearCommonModule (L i).κ (L i).h K (ρ.mod Y X i) (ρ'.mod Y' X' i) (N * η) := by
    filter_upwards [p, q, a, b, iso] with i p q a b ⟨g, iso⟩
    obtain ⟨f, near⟩ := q.1.near
    have inv {V : (L i).Mod} {c} (h : (L i).κ.Inverts V c) : (L i).κ.Inverts (spaces (hasRows_rowModule V)) c := fun y m =>
      isoError_eq_zero_iff.1 ((isoError_act (pointRowsModuleIso V) ..).trans (isoError_eq_zero_iff.2 (h y m)))
    exact (((p.1.nearCommonModule_of_casts ⟨p.1.finite, g.comp f, fun n m => le_of_eq_of_le (by simp only [error, Shadow.comp, imageLength_epi_comp, objectLength_congr (asIso (g.app (rung m)))]) (near n m)⟩
      (x.2.1.isOnto X i) (hasRows_rowModule _) (hasRows_rowModule _) fun n m => ⟨inv (a n m).2, inv (b n m).2⟩).iso (pointRowsModuleIso _).symm).symm.iso (pointRowsModuleIso _).symm).symm
  replace x := fit ρ le x; replace y := fit ρ' le' y
  generalize ρ.mod Y X = V, ρ'.mod Y' X' = W at roof x y a
  choose Z u v k using fun i => show ∃ (Z : (L i).Mod) (u : Z ⟶ V i) (v : Z ⟶ W i), NearCommonModule (L i).κ (L i).h K (V i) (W i) (N * η) → ∀ n ∈ Icc 1 K,
      letI a := n • (L i).h; (L i).κ.Inverts Z a ∧ isoError (u.app a) ≤ N * η ∧ isoError (v.app a) ≤ N * η from
    (em (NearCommonModule (L i).κ (L i).h K (V i) (W i) (N * η))).elim (fun ⟨Z, u, v, k⟩ => ⟨Z, u, v, fun _ n m => (k n m).imp_left And.left⟩) fun no => ⟨V i, 0, 0, (no ·|>.elim)⟩
  have fZ : IsFit 𝒰 K Z := ⟨m + N * η, (roof.and a).mono fun i h n o => (k i h.1 n o).symm.imp_left fun l => by
    linarith [l.1, isoError_eq ((u i).app (n • (L i).h)), rank_le_tgt ((u i).app (n • (L i).h)), (h.2 n o).1]⟩
  have sum {f : ℕ → ℝ} (l : ∀ n ∈ Icc 1 K, f n ≤ N * η) : ∑ n ∈ Icc 1 K, f n ≤ K * (N * η) := by simpa using sum_le_sum l
  grw [abs_sub_le _ (σ Z), abs_sub_comm, rank.near u fZ x (roof.mono fun i h => sum (k i h · · |>.2.1)), rank.near v fZ y (roof.mono fun i h => sum (k i h · · |>.2.2))]; linarith

end Generic

namespace Prime.Strong.Chart
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Matrix
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K P : Type} [OpField K₀] [OpField K] {𝓡 : Subring K₀} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n n' : Deg H → ℕ} {a b : Deg H}
  {S : Acts 𝓡 𝕐 n} {S' : Acts 𝓡 𝕐 n'} {M M' : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {V V' : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (splits : Splits 𝓡)
  (J : Chart S 𝓡.subtype M) (J' : Chart S' 𝓡.subtype M') (ρ : Rep K 𝓡) (I : Chart S ρ.ψ V) (I' : Chart S' ρ.ψ V')

def Match (p : Cvx a.1) (q : Cvx b.1) (f : M.obj a ⟶ M'.obj b) (g : V.obj a ⟶ V'.obj b) : Prop := ∃ T : Matrix (Fin (n' b)) (Fin (n a)) 𝓡,
  (∀ v, J'.ι q (f.hom v) = T.map 𝓡.subtype *ᵥ J.ι p v) ∧ ∀ v, I'.ι q (g.hom v) = T.map ρ.ψ *ᵥ I.ι p v

def IsLocal (f : M ⟶ M') : Prop := ∀ {a : Deg H} (p : Cvx a.1), ∃ T : Matrix (Fin (n' a)) (Fin (n a)) 𝓡, ∀ v, J'.ι p ((f.app a).hom v) = T.map 𝓡.subtype *ᵥ J.ι p v

variable {J J' ρ I I'}

theorem IsLocal.exists_match {f} (h : J.IsLocal J' f) (full : I'.IsFull) (p : Cvx a.1) : ∃ g, Match J J' ρ I I' p p (f.app a) g := by
  obtain ⟨T, e⟩ := h p
  refine ⟨ModuleCat.ofHom ((LinearEquiv.ofInjective _ (I'.inj p)).symm.toLinearMap ∘ₗ
    (Mx.lin ((S' a a 1).map ρ.ψ) ∘ₗ Mx.lin (T.map ρ.ψ) ∘ₗ I.ι p).codRestrict _ fun _ => full p _), S' a a 1 * T, fun v => ?_, fun v => ?_⟩ <;> rw [Matrix.map_mul, ← mulVec_mulVec]
  · rw [← e]; simpa using J'.comm p p (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) ((f.app a).hom v)
  exact LinearEquiv.ofInjective_symm_apply (h := I'.inj p) ..

theorem Match.keeps {p : Cvx a.1} {q : Cvx b.1} {f g} (h : Match J J' ρ I I' p q f g) {X : Generic.Part M} {Y : Generic.Part M'} (l : X.row a ≤ (Y.row b).comap f.hom) :
    (J.special splits ρ I X).row a ≤ ((J'.special splits ρ I' Y).row b).comap g.hom := fun v m => by
  obtain ⟨T, x, y⟩ := h
  rw [J.row_special splits ρ I p] at m; rw [J'.row_special splits ρ I' q, Submodule.mem_comap, Submodule.mem_comap, y]
  refine ρ.map_fixed ((J.mul_proj splits p).2 fun v m => ?_) m
  rw [Matrix.map_mul, ← mulVec_mulVec, ← x]; exact (J'.mul_proj splits q).1 (by rw [one_sub_mul, (J'.proj_spec splits Y q).1, sub_self]) _ (l m)

theorem Match.sub {p : Cvx a.1} {q : Cvx b.1} {f g f' g'} : Match J J' ρ I I' p q f g → Match J J' ρ I I' p q f' g' → Match J J' ρ I I' p q (f - f') (g - g') :=
  fun ⟨T, x, y⟩ ⟨U, z, w⟩ => ⟨T - U, by simp [x, z, Matrix.map_sub, sub_mulVec], by simp [y, w, Matrix.map_sub, sub_mulVec]⟩

theorem Match.comp {c : Deg H} {k : Deg H → ℕ} {S₂ : Acts 𝓡 𝕐 k} {M₂ V₂} {J₂ : Chart S₂ 𝓡.subtype M₂} {I₂ : Chart S₂ ρ.ψ V₂} {p : Cvx a.1} {q : Cvx b.1} {r : Cvx c.1} {f g f' g'} :
    Match J J' ρ I I' p q f g → Match J' J₂ ρ I' I₂ q r f' g' → Match J J₂ ρ I I₂ p r (f ≫ f') (g ≫ g') := fun ⟨T, x, y⟩ ⟨U, z, w⟩ => by
  refine ⟨U * T, fun v => ?_, fun v => ?_⟩ <;> rw [Matrix.map_mul, ← mulVec_mulVec]; exacts [x v ▸ z _, y v ▸ w _]

set_option maxHeartbeats 800000 in
theorem exists_shadow {f : M ⟶ M'} {f' : M' ⟶ M} (x : J.IsLocal J' f) (y : J'.IsLocal J f') (inv : ∀ a v, (f'.app a).hom ((f.app a).hom v) = v) (full : I.IsFull) (full' : I'.IsFull)
    (Y X : Generic.Part M) {W : Set (Deg H)} (cv : ∀ a : W, Cvx a.1.1) : ∃ g : Shadow ((J.special splits ρ I Y).mod (J.special splits ρ I X))
      ((J'.special splits ρ I' (Y.map f)).mod (J'.special splits ρ I' (X.map f))) W, ∀ a, IsIso (g.app a) := by
  choose g u using fun a => IsLocal.exists_match (I := I) x full' (cv a)
  choose g' v using fun a => IsLocal.exists_match (I := I') y full (cv a)
  have forth (Z : Generic.Part M) (a) := (u a).keeps splits (X := Z) (Y := Z.map f) (Submodule.le_comap_map ..)
  have back (Z : Generic.Part M) (a) := (v a).keeps splits (X := Z.map f) (Y := Z) (by rintro _ ⟨w, m, rfl⟩; rwa [Submodule.mem_comap, inv])
  refine ⟨⟨fun a => Generic.Part.step (g a) (forth Y a) (forth X a), fun a b s m => ?_⟩, fun a => ⟨Generic.Part.step (g' a) (back Y a) (back X a), ?_, ?_⟩⟩
  · rw [Generic.Part.act_mod m, Generic.Part.act_mod m]
    have := ((Match.comp (J' := J) (I' := I) ⟨_, J.comm (cv a) (cv b) m, I.comm (cv a) (cv b) m⟩ (u b)).sub
      ((u a).comp (J₂ := J') (I₂ := I') ⟨_, J'.comm (cv a) (cv b) m, I'.comm (cv a) (cv b) m⟩)).keeps splits (X := Y) (Y := X.map f) (by simp [f.comm])
    exact Generic.Part.hom_ext fun w i => Subtype.ext ((Submodule.Quotient.eq _).2 (this i))
  · have := (((u a).comp (v a)).sub (f' := 𝟙 _) (g' := 𝟙 _) ⟨1, by simp, by simp⟩).keeps splits (X := Y) (Y := X) fun w _ => by simp [inv]
    exact Generic.Part.hom_ext fun w i => Subtype.ext ((Submodule.Quotient.eq _).2 (this i))
  have := (((v a).comp (u a)).sub (f' := 𝟙 _) (g' := 𝟙 _) ⟨1, by simp, by simp⟩).keeps splits (X := Y.map f) (Y := X.map f) (by
    rintro _ ⟨w, -, rfl⟩; exact ⟨0, zero_mem _, by simp [inv]⟩)
  exact Generic.Part.hom_ext fun w i => Subtype.ext ((Submodule.Quotient.eq _).2 (this i))

end FormsAsCovers.Summit.Prime.Strong.Chart
