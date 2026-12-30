import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CoverAsEndomorphism

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Products.Lat
open Summit.Model (dim)
open Roofs (Cv)

variable {P κ : Type} [Divisors P] {d n₀ m : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {Y Y' Y'' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {M'' : Y''.Mod H}
  {a h : Deg H} {w w' x x' B B' : ℝ} {s s' : Set (M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a)}

theorem IsLight.trans (u : IsLight M M' w B) (v : IsLight M' M'' w' (w * B')) (z : 0 ≤ w') : IsLight M M'' (w' * w) (B + B') :=
  ⟨fun c => (v.size c).trans (by grw [u.size c]; exact le_of_eq (by ring)), fun {_ _ _ δ} p q l k => (v.kernels p q (half_pos l)
    (u.kernels p (q.add (Cv.smul (a := Tests.Space.polar H) H.2 (δ / 2))) (half_pos l) (by convert k using 1; exact (add_assoc ..).trans (congrArg _
      ((add_smul ..).symm.trans (by rw [add_halves])))))).mono (mul_assoc ..).ge⟩

theorem keeps_trans {f : Rough.Copy w M M'} {g : Rough.Copy w' M' M''} (u : f.Keeps n₀) (v : g.Keeps n₀) : (f.trans g).Keeps n₀ := fun _ _ _ p q l =>
  (congrArg (g.lim _ _) (u p q l)).trans (Rough.Copy.Takes.after ⟨p, q, v p q l, (v p q l).trans (g.corner_comm p q _)⟩ p _)

def fixingMaps (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) : Set (M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a) := {p | ∀ v ∈ V, p v = v}

variable (M h) in
structure Fills (s : Set (M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a)) (m : ℕ) (x : ℝ) : Prop where
  row : Cv a
  low : Cv (a - h)
  out : ∃ u : Fin (m + 1) → Shifted M h, (∀ p ∈ s, ∀ l y, p ((u l).app (a - h) a y) = (u l).app (a - h) a y) ∧ x ≤ xs (⨆ l, ((u l).app (a - h) a).range) ⊥

theorem Fills.mono (k : Fills M h s m x) (i : s' ⊆ s) (l : x' ≤ x) : Fills M h s' m x' := ⟨k.1, k.2, k.out.imp fun _ k => ⟨fun p m => k.1 p (i m), l.trans k.2⟩⟩

theorem Fills.copy [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)] (k : Fills M h s m x) (f : Rough.Copy w M M') (z : 0 ≤ w) :
    Fills M' h (f.lim a a '' s) m (w * x) := by
  obtain ⟨p, q, u, fix, large⟩ := k
  have e l : (f.hom (u l)).app (a - h) a = f.lim _ _ ((u l).app (a - h) a) := by
    have := f.app (u l) q (p.is (sub_add_cancel ..).symm); rwa [sub_add_cancel] at this
  have holds : f.Holds a (⨆ l, ((u l).app (a - h) a).range) (⨆ l, ((f.hom (u l)).app (a - h) a).range) := by
    simp only [← Finset.sup_univ_eq_iSup, LinearMap.range_eq_map]
    induction Finset.univ (α := Fin (m + 1)) using Finset.cons_induction with
    | empty => exact .bot p
    | cons l _ _ k => rw [Finset.sup_cons, Finset.sup_cons]; exact ((Rough.Copy.Holds.top q).map (f.takes_hom _ q p (sub_add_cancel ..))).sup k
  refine ⟨p, q, (f.hom <| u ·), Set.forall_mem_image.2 fun v i l y => ?_, (mul_le_mul_of_nonneg_left large z).trans (holds.excess_map_lim_bot_eq_mul.ge.trans (relLength_mono₂ holds.corner_le le_rfl))⟩
  rw [e, ← LinearMap.comp_apply, ← f.comp q p]; exact congrArg (f.lim _ _ · y) (LinearMap.ext (fix v i l))

variable [Fintype κ] [DecidableEq κ]

theorem card_mul_le {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ U]
    {G : Submodule Kᵐᵒᵖ V} {A} (σ : U →ₗ[Kᵐᵒᵖ] κ → V) (l : ∀ i, G ≤ (Submodule.map σ A).comap (.single _ (fun _ => V) i)) : Fintype.card κ * xs G ⊥ ≤ xs A ⊥ := by
  rw [← excess_pi_const, Submodule.pi_univ_bot, ← Submodule.iSup_map_single]
  exact (relLength_mono₂ (iSup_le fun i => Submodule.map_le_iff_le_comap.2 (l i)) (Submodule.map_bot σ).le).trans (relLength_map_le₂ σ A ⊥)

def cell (p : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a) (i j : κ) : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a := .proj (φ := fun _ => M.obj a) i ∘ₗ p ∘ₗ .single _ (fun _ => M.obj a) j

theorem sum_cell (p : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a) (v i) : p v i = ∑ j, cell p i j (v j) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  rfl

theorem lim_trans (f : Rough.Copy w M M') (g : Rough.Copy w' M' M'') (p) : ((f.trans g).pow κ).lim a a p = (g.pow κ).lim a a ((f.pow κ).lim a a p) :=
  LinearMap.ext fun v => funext fun i => (Rough.Copy.pow_apply (f := f.trans g) (sum_cell p) v i).trans
    (Rough.Copy.pow_apply (f := g) (Rough.Copy.pow_apply (f := f) (sum_cell p)) v i).symm

theorem exists_swap [∀ a, IsLat Y.C (M.obj a)] (f : Rough.Copy w (power M κ) M') (c : Cv a) : ∃ σ : Shifted (power M' κ) 0, ∀ y : κ → M'.obj a,
    (∀ i, σ.app a a (σ.app a a y) i = f.lim a a .id (y i)) ∧ ∀ p, (∀ i, f.lim a a p (y i) = y i) → (((diagonal M κ).trans f).pow κ).lim a a p (σ.app a a y) = σ.app a a y := by
  let T a (k i : κ) : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a := .single _ (fun _ => M.obj a) k ∘ₗ .proj (φ := fun _ => M.obj a) i
  obtain ⟨σ, e⟩ : ∃ σ : Shifted (power M' κ) 0, ∀ (y : κ → M'.obj a) i, σ.app a a y i = ∑ k, f.lim a a (T a k i) (y k) := by
    let t k i : power M κ ⟶ power M κ := ⟨fun a => ModuleCat.ofHom (T a k i), fun a b x => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j =>
      (Pi.apply_single (fun _ => (M.act a b x).hom) (fun _ => map_zero _) k (v i) j).symm⟩
    refine ⟨.matrix fun i k => f.hom (still (t k i)), fun y i => (Shifted.matrix_apply ..).trans (Finset.sum_congr rfl fun k _ => ?_)⟩
    have := f.app (still (t k i)) c (c.add .zero)
    rw [add_zero, still_app] at this; exact congr($this _)
  have sum (y : κ → M'.obj a) (U : κ → (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a) : ∑ j, f.lim a a (U j) (σ.app a a y j) = ∑ k, f.lim a a (∑ j, U j ∘ₗ T a k j) (y k) := by
    simp only [e, map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => congr($(f.comp c c (T a k j) (U j)) (y k)).symm)
  refine ⟨σ, fun y => ⟨fun i => ?_, fun p fix => funext fun i => ?_⟩⟩
  · have z k : ∑ j, T a j i ∘ₗ T a k j = if i = k then .id else 0 := LinearMap.ext fun v => funext fun l => by by_cases e : i = k <;> simp [T, e]
    rw [e, sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun x _ n => by rw [z, ite_eq_right n.symm]; simp, z, ite_eq_left rfl]
  refine (Rough.Copy.pow_apply (f := (diagonal M κ).trans f) (sum_cell p) _ i).trans ((sum y fun j => (cell p i j).compLeft κ).trans
    (.trans (Finset.sum_congr rfl fun k _ => ?_) (e y i).symm))
  conv_rhs => rw [← fix, ← LinearMap.comp_apply, ← f.comp c c]
  refine congrArg (f.lim a a · (y k)) (LinearMap.ext fun v => funext fun l => ?_)
  by_cases e : l = k <;> simp [T, e, ← sum_cell]

theorem Fills.swap [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)] {f : Rough.Copy w (power M κ) M'} {s} (k : Fills M' h (f.lim a a '' s) m x) (one : .id ∈ s) :
    Fills (power M' κ) h ((((diagonal M κ).trans f).pow κ).lim a a '' s) m (Fintype.card κ * x) := by
  obtain ⟨p, q, u, fix, large⟩ := k
  obtain ⟨σ, k⟩ := exists_swap f p
  have e l : ∃ π : Shifted (power M' κ) h, ∀ y, π.app (a - h) a y = σ.app a a fun i => (u l).app _ _ (y i) := ⟨(((u l).pow κ).comp σ).cast (add_zero h), by
    obtain ⟨b, rfl⟩ : ∃ b, b + h = a := ⟨_, sub_add_cancel ..⟩
    rw [add_sub_cancel_right]; exact fun _ => rfl⟩
  choose π e using e
  rw [Set.forall_mem_image] at fix
  refine ⟨p, q, π, Set.forall_mem_image.2 fun v i l y => by rw [e]; exact (k _).2 v fun _ => fix i l _,
    (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)).trans (card_mul_le (U := κ → M'.obj a) (σ.app a a) fun i => iSup_le fun l => ?_)⟩
  rintro _ ⟨v, rfl⟩
  refine ⟨_, Submodule.mem_iSup_of_mem l ⟨Pi.single i v, e ..⟩, funext fun j => ((k _).1 j).trans ((fix one l _).trans ?_)⟩
  exact Pi.apply_single (fun _ => (u l).app (a - h) a) (fun _ => map_zero _) i v j

namespace Site

variable (S : Site n₀ M fun _ : Unit => h) (m)

def single : Rough.Copy 1 M S.E.M where
  lim b b' := .mk' (fun u => (S.C.map b b' (ModuleCat.ofHom u)).hom) fun u v => congr($(map_add (S.C.map b b') (ModuleCat.ofHom u) (ModuleCat.ofHom v)).hom)
  comp p q u v := congr($(S.C.comp p q (ModuleCat.ofHom u) (ModuleCat.ofHom v)).hom)
  rank u p q := (S.C.rank p q u).trans (one_mul _).symm
  hom u := .ofHom (S.C.hom u.toHom)
  app u _ p _ := by rw [Shifted.ofHom_app, GrMod.act_one, S.C.app _ p]; rfl

abbrev manyCopiesSite : Site n₀ (many S.E (Fin (m + 1))).M fun _ : Fin (m + 1) => h :=
  ⟨_, many S.E (Fin (m + 1)), S.F, ⟨fun _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, id, fun _ _ => rfl⟩, fun _ => 0, fun l c =>
    ⟨fun b => ModuleCat.ofHom (.single _ (fun _ => S.E.M.obj (b + h)) l ∘ₗ ((S.u () c).app b).hom), fun a b x => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j =>
      (congrArg (Pi.single (M := fun _ => S.E.M.obj (b + h)) l · j) congr($((S.u () c).comm a b x) v)).trans
        (Pi.apply_single (fun _ => (S.E.M.act (a + h) (b + h) x).hom) (fun _ => map_zero _) l _ j).symm⟩⟩

def diagonalCopy : Rough.Copy (2 * (Fintype.card (Fin (m + 1)) * 1)) M (S.manyCopiesSite m).mod := (S.single.trans (diagonal S.E.M (Fin (m + 1)))).trans (S.manyCopiesSite m).copy

theorem keeps_diagonalCopy : (S.diagonalCopy m).Keeps n₀ := keeps_trans (keeps_trans (f := S.single) (g := diagonal S.E.M (Fin (m + 1)))
  (fun _ _ _ p _ l => congr($(S.C.scalar p l).hom ∘ₗ $((S.map_id p).symm).hom)) fun _ _ _ _ _ _ => rfl) (S.manyCopiesSite m).keeps

theorem fills {N} (lies : S.Lies N a) (p : Cv a) (q : Cv (a - h)) :
    Fills (S.manyCopiesSite m).mod h ((S.diagonalCopy m).lim a a '' fixingMaps (N.1 a)) m (Fintype.card (Fin (m + 1)) * xs ((S.roof ()).1 a) ⊥) := by
  have e l y c j : (((S.manyCopiesSite m).gen l).app (a - h) a y).1 c j = Pi.single (M := fun _ => S.E.M.obj a) l (((S.gen ()).app (a - h) a (0, y.2)).1 c) j :=
    Pi.apply_single (fun _ => (S.E.M.act (a - h + h) a 1).hom) (fun _ => map_zero _) l _ j
  have := (S.manyCopiesSite m).isPlain.space a
  refine ⟨p, q, (S.manyCopiesSite m).gen, Set.forall_mem_image.2 fun v i l y => Prod.ext (funext₂ fun c j => ?_) rfl,
    card_mul_le (U := (S.manyCopiesSite m).mod.obj a) (V := S.mod.obj a) (.pi fun l => ((LinearMap.proj (φ := fun _ => S.E.M.obj a) l).compLeft Bool).prodMap 0) fun l => ?_⟩
  · exact (congrArg (S.single.lim a a v) (e ..)).trans ((Pi.apply_single (fun _ => S.single.lim a a v) (fun _ => map_zero _) l _ j).trans
      ((congrArg (fun z : S.mod.obj a => Pi.single (M := fun _ => S.E.M.obj a) l (z.1 c) j) (lies.fix p v i _ ⟨(0, y.2), trivial, rfl⟩)).trans (e ..).symm))
  rintro _ ⟨y, -, rfl⟩
  refine ⟨_, Submodule.mem_iSup_of_mem l ⟨(0, y.2), rfl⟩, funext fun j => Prod.ext (funext fun c => (e ..).trans ?_) ?_⟩
  · exact (Pi.apply_single (fun _ (z : S.mod.obj a) => z.1 c) (fun _ => rfl) l ((S.gen ()).app _ a y) j).symm
  · exact ((Pi.apply_single (fun _ (z : S.mod.obj a) => z.2) (fun _ => rfl) l ((S.gen ()).app _ a y) j).trans (congrFun (Pi.single_zero l) j)).symm

end Site

structure Load (n₀ : ℕ) (M : Y.Mod H) where
  {Y' : X.Over}
  {M' : Y'.Mod H}
  {w : ℝ}
  copy : Rough.Copy w M M'
  pos : 0 < w
  keeps : copy.Keeps n₀
  isSheaf : Rough.IsSheaf M'

namespace Load

def refl (k : Rough.IsSheaf M) : Load n₀ M :=
  ⟨(⟨fun _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => (one_mul _).symm, id, fun _ _ _ _ => rfl⟩ : Rough.Copy 1 M M), one_pos, fun _ _ _ _ _ _ => rfl, k⟩

variable (L : Load n₀ M) (L' : Load n₀ L.M')

abbrev trans : Load n₀ M := ⟨L.copy.trans L'.copy, mul_pos L'.pos L.pos, keeps_trans L.keeps L'.keeps, L'.isSheaf⟩

def Covers (h : Deg H) (V : Submodule Y.Cᵐᵒᵖ ((power M κ).obj a)) (m : ℕ) (x : ℝ) : Prop := Fills (power L.M' κ) h ((L.copy.pow κ).lim a a '' fixingMaps V) m (L.w * x)

variable {L L'} {V : Submodule Y.Cᵐᵒᵖ ((power M κ).obj a)}

theorem Covers.trans (k : L.Covers h V m x) (L') : (L.trans L').Covers h V m x :=
  have := (isPlain_power κ L.isSheaf.plain).space
  have := (isPlain_power κ L'.isSheaf.plain).space
  (Fills.copy k (L'.copy.pow κ) L'.pos.le).mono (Set.image_subset_iff.2 fun p i => ⟨_, ⟨p, i, rfl⟩, (lim_trans ..).symm⟩) (mul_assoc ..).le

theorem Covers.after {V' : Submodule L.Y'.Cᵐᵒᵖ ((power L.M' κ).obj a)} (k : L'.Covers h V' m x') (i : (fixingMaps V).MapsTo ((L.copy.pow κ).lim a a) (fixingMaps V')) (l : L.w * x ≤ x') :
    (L.trans L').Covers h V m x :=
  Fills.mono k (Set.image_subset_iff.2 fun _ m => ⟨_, i m, (lim_trans ..).symm⟩) ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left l L'.pos.le))

end Load

theorem isLight_refl [∀ a, IsLat Y.C (M.obj a)] (z : 0 ≤ B) : IsLight M M 1 B :=
  ⟨fun c => (le_add_of_nonneg_right (mul_nonneg z (Model.dim_nonneg.trans_eq (vol_eq (X := X) c).symm))).trans (one_mul _).ge,
    fun {_ _ _ δ} _ _ _ k => (k.anti (Rk_finite ⊤ ⊥) (Cv.smul (a := Tests.Space.polar H) H.2 δ).is).mono (one_mul _).ge⟩

theorem exists_load (E : Y.Sheaf H) {N : GradedSubmodules (power E.M κ)} (p : Cv a) (q : Cv (a - h)) (z : 0 ≤ B) (l : x ≤ dim (power E.M κ) a)
    (k : (0 : ℝ) < Fintype.card κ → ∃ S : Site n₀ (power E.M κ) fun _ : Unit => h, S.E.IsLike (many E κ) ∧ S.F.IsFree (2 * (Fintype.card κ * ((m + 1) * B))) ∧
      S.Lies N a ∧ 2 * x ≤ xs ((S.roof ()).1 a) ⊥) : ∃ L : Load n₀ E.M, IsLight E.M L.M' L.w B ∧ L.Covers h (N.1 a) m x := by
  obtain e | pos := (Nat.cast_nonneg (α := ℝ) (Fintype.card κ)).eq_or_lt
  · rw [dim_power, ← e, zero_mul] at l
    exact ⟨.refl (Cover.none (κ := κ) (κ' := κ) (n₀ := n₀) (h := h) E).isSheaf, isLight_refl z, p, q, fun _ => ⟨0, by simp⟩, fun p _ _ _ => map_zero p,
      (one_mul x).trans_le (l.trans (relLength_nonneg ..))⟩
  obtain ⟨S, like, free, lies, large⟩ := k pos
  have := (S.manyCopiesSite m).isPlain.space
  have one : IsLight E.M (many S.E (Fin (m + 1))).M (Fintype.card (Fin (m + 1)) * Fintype.card κ) 0 :=
    ⟨fun c => (dim_power _ _).trans_le (by rw [show dim S.E.M _ = _ from (like.size c).trans (dim_power κ _)]; exact le_of_eq (by ring)),
      fun p q z k => (kernels_power (Fin (m + 1)) (like.kernels p q z (kernels_power κ k))).mono (mul_assoc ..).ge⟩
  have two := one.trans (B' := B) (Site.isLight (S := S.manyCopiesSite m) ⟨fun _ => rfl, fun _ => id, fun p q z k =>
    ((isLight_refl (M := (many S.E (Fin (m + 1))).M) le_rfl).kernels p q z k).mono (one_mul _).le⟩ free (le_of_eq (by simp; ring))) two_pos.le
  refine ⟨⟨(diagonal E.M κ).trans (S.diagonalCopy m), mul_pos (by simp; positivity) pos, keeps_trans (fun _ _ _ _ _ _ => rfl) (S.keeps_diagonalCopy m), (S.manyCopiesSite m).isSheaf⟩,
    by simpa only [zero_add, mul_one, mul_assoc] using two, ((S.fills m lies p q).swap fun _ _ => rfl).mono subset_rfl ?_⟩
  grw [← large]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Products.Bridges
