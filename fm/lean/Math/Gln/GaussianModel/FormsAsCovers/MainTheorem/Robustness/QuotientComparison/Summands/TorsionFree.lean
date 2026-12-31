import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.InteriorDefects

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Pairs

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset Matrix Summit.Prime.Strong
open GaussianFoundations.TestsBoundedBy (spare)
open Robustness.Compare (hit sectionAction_sectionAction map_sectionAction socle IsNearIsoToQuotients rk_iInf)
open Robustness.Link (gauge_le)
open Robustness.Covers (Cvx)

variable {P ι J F : Type} [Limit.Divisors P] {d n : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ : Change 𝕐.C 𝕐.Fn 𝕋.base.C 𝕋.base.Fn} {a b c : Deg H}

namespace Leaf

variable (T : Leaf H 𝕋 χ) (𝒯 : Set (Deg H))

noncomputable def torsion : Generic.Part T.V where
  row a := T.Y.row a ⊓ ⨅ (b ∈ 𝒯) (_ : Weak.ample H b) (s ∈ 𝕐.all.sec ↑(b - a)), (T.X.row b).comap (hit T.V a b s)
  keeps a b x deg v m := ⟨T.Y.keeps deg m.1, by
    obtain ⟨s, i, rfl⟩ := Tests.Filtration.exists_of deg
    have k := m.2; simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap] at k ⊢
    exact fun c p q t j => sectionAction_sectionAction (M := T.V) i j v ▸ k c p q _ (𝕐.all.mul_mem_sub i j)⟩

variable {T 𝒯} in
theorem mem_torsion {v} : v ∈ (T.torsion 𝒯).row a ↔ v ∈ T.Y.row a ∧ ∀ b ∈ 𝒯, Weak.ample H b → ∀ s ∈ 𝕐.all.sec ↑(b - a), hit T.V a b s v ∈ T.X.row b := by
  simp only [torsion, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]

theorem le_torsion : T.X ≤ T.torsion 𝒯 := fun a _ m => mem_torsion.2 ⟨T.le a m, fun _ _ _ _ _ => T.X.keeps (Tests.Filtration.of_mem ..) m⟩

theorem map_torsion (g : Weak.ample H a) : ((T.torsion 𝒯).row a).map (T.val a) =
    (T.Y.row a).map (T.val a) ⊓ ⨅ (b ∈ 𝒯) (_ : Weak.ample H b) (s ∈ 𝕐.all.sec ↑(b - a)), ((T.X.row b).map (T.val b)).comap (Mx.lin (T.Γ.R.act a b s)) := by
  rw [Submodule.map_inf_eq_map_inf_comap]; refine congrArg _ (Submodule.ext fun v => mem_torsion.trans (and_congr_right' ?_))
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf]
  refine forall₅_congr fun b _ q s m => ?_
  rw [Mx.lin_apply, T.of.comm g q m]; exact (T.inj q).mem_set_image.symm

noncomputable abbrev clean : Leaf H 𝕋 χ := { T with
  X := T.torsion 𝒯, le := fun _ => inf_le_left
  odd := fun {a} g => List.forall_mem_cons.2 ⟨by
    have y := T.odd g T.Y (by simp); have x {b} (q : Weak.ample H b) := T.odd q T.X (by simp)
    rw [T.map_torsion 𝒯 g]
    refine ⟨saturated_iff_fg.1 fun U z => le_inf (saturated_iff_fg.2 y.1 (le_zero_iff.1 ((Rk.anti_right inf_le_left).trans z.le))) ?_, fun γ v m => ⟨y.2 γ v m.1, ?_⟩⟩
    · exact le_iInf₂ fun b p => le_iInf fun q => le_iInf₂ fun s m => (saturated_iff_fg.2 (x q).1).comap _ (le_zero_iff.1 ((Rk.anti_right
        (inf_le_right.trans (iInf₂_le_of_le b p (iInf_le_of_le q (iInf₂_le s m))))).trans z.le))
    have k := m.2; simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap, Mx.lin_apply] at k ⊢
    intro b p q s i
    have j := 𝕐.hasSwaps.copy γ⁻¹ i
    convert (x q).2 γ _ (k b p q _ j) using 1
    conv_lhs => rw [← smul_inv_smul γ s, T.Γ.smul γ j]
    ext; simp [mulVec, dotProduct, smul_sum], List.forall_mem_singleton.2 (T.odd g T.Y (by simp))⟩ }

end Leaf

variable [Fintype ι] [DecidableEq ι] [Fintype F] {T : ι → Leaf H 𝕋 χ} {side : ι → Bool} {x y : ι → 𝕋.base.C} {w : J → ι → 𝕋.base.C} {R : Submodule 𝕋.base.Cᵐᵒᵖ (ι → 𝕋.base.C)} {η : ℝ} {ε : ENNReal}

theorem side_le {K : Type} [OpField K] {V : ι → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module Kᵐᵒᵖ (V l)] (Y A B : ∀ l, Submodule Kᵐᵒᵖ (V l)) (side : ι → Bool) (j)
    {U U' : Submodule Kᵐᵒᵖ (∀ l, Y l)} (h : ∀ v ∈ U, (∀ l, side l = j → (v l).1 ∈ A l) ∧ ((∀ l, side l = j → (v l).1 ∈ B l) → v ∈ U')) : Rk U U' ≤ ∑ l, Rk (A l) (B l) := by
  rw [← Rk.pi]
  refine gauge_le Rk (.piMap fun l => if side l = j then (Y l).subtype else 0) fun v m => ⟨fun l _ => ?_, fun k => (h v m).2 fun l e => by simpa [e] using k l trivial⟩
  by_cases e : side l = j; exacts [by simpa [e] using (h v m).1 l e, by simp [e]]

def Leaf.Row.Spells {T : Leaf H 𝕋 χ} {x y} (r : T.Row x y a) (r' : T.Row x y b) (s : 𝕐.Ring) (w : 𝕋.base.C) : Prop :=
  ∀ u t, (r.down *ᵥ T.val a u = r.col *ᵥ fun _ => t) → r'.down *ᵥ T.val b (hit T.V a b s u) = r'.col *ᵥ fun _ => w * t

set_option maxHeartbeats 1000000 in
theorem single_le (h : Relates side x y w R η) (𝒯 : ι → Set (Deg H)) {t : ι → Deg H} (r : ∀ l, (T l).Row (x l) (y l) a) (r' : ∀ l, (T l).Row (x l) (y l) (t l)) {M : Type} [AddCommGroup M]
    [Module 𝕋.base.Cᵐᵒᵖ M] (φ : F → (total T).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] M) (u : Fin n → M →ₗ[𝕋.base.Cᵐᵒᵖ] ∀ l, (T l).Y.row (t l)) (one : ∃ j, ∀ l, w j l = (r' l).p)
    (letters : ∀ i m, ∃ j, ∀ l, ∃ s, (r l).Spells (r' l) s (w j l) ∧ ∀ v, (u i (φ m v) l).1 = hit (T l).V a (t l) s (v l)) (few : ∑ l, Rk (((T l).torsion (𝒯 l)).row (t l)) ((T l).X.row _) ≤ ε) (j k)
    {A B : Submodule 𝕋.base.Cᵐᵒᵖ M} (dies : ∀ i, ∀ v ∈ A, ∀ l, side l = j → (u i v l).1 ∈ ((T l).torsion (𝒯 l)).row _)
    (inj : ∀ U : Submodule 𝕋.base.Cᵐᵒᵖ M, (∀ i, ∀ v ∈ U, ∀ l, side l = k → (u i v l).1 ∈ (T l).X.row _) → Rk U B ≤ ε) :
    Rk ((⨆ m, (relation r R).map (φ m)) ⊓ A) B ≤ n * ((Fintype.card F + 2) * .ofReal η + ε) + ε := by
  let f := LinearMap.piMap fun l => Mx.lin (r' l).down ∘ₗ (T l).val (t l) ∘ₗ ((T l).Y.row (t l)).subtype
  let g := LinearMap.piMap fun l => Mx.lin (r' l).col ∘ₗ .pi fun _ => .id
  let N (X : ∀ l, Generic.Part (T l).V) j : Submodule 𝕋.base.Cᵐᵒᵖ (∀ l, (T l).Y.row (t l)) := .pi {l | side l = j} fun l => ((X l).row (t l)).comap (Submodule.subtype _)
  obtain ⟨o, e⟩ := one
  have old := (rank_comap_map_le_of_pairs (f := f) (g := g) (N := N (T · |>.X)) h o (fun l => e l ▸ (r' l).keeps) (le_antisymm (by
    rintro _ ⟨v, rfl⟩
    choose t m eq using fun l => ((r' l).top _).1 (v l).2
    exact ⟨t, fun l _ => QuaternionForms.mem_img.2 (m l), (funext eq).symm⟩) (by
    rintro _ ⟨t, m, rfl⟩
    choose v eq using fun l => (r' l).onto (t l)
    exact ⟨fun l => ⟨_, ((r' l).top _).2 ⟨_, QuaternionForms.mem_img.1 (m l trivial), eq l⟩⟩, funext eq⟩)) (fun eq => forall₂_congr fun l _ => e l ▸ (r' l).bot (congrFun eq l).symm) j).2 k
  have into i : Rk ((⨆ m, (relation r R).map (φ m)).map (u i)) ((R.map g).comap f) ≤ Fintype.card F * .ofReal η := by
    rw [Submodule.map_iSup]
    refine (Rk.iSup_le_sum ..).trans ((sum_le_card_nsmul _ _ (.ofReal η) fun m _ => ?_).trans_eq (by simp))
    choose j s spells val using letters i m
    refine le_trans ?_ (h.keeps j)
    rw [Rk.map_left, Rk.map_left, Rk.map_left, ← Rk.self_inf R]
    refine (Rk.anti_right (Y' := relation r (R ⊓ R.comap (Mx.lin (.diagonal (w j))))) fun v k => ?_).trans ((Rk.comap_le ..).trans (Rk.map_le ..))
    obtain ⟨τ, k, e⟩ := (mem_relation r).1 k
    refine ⟨_, k.2, funext fun l => Eq.symm (.trans (congrArg ((r' l).down *ᵥ (T l).val _ ·) ?_) ((spells l _ _ (e l)).trans (congrArg _ (funext fun _ => (mulVec_diagonal ..).symm))))⟩
    exact val l v
  have near : Rk (N (fun l => (T l).torsion (𝒯 l)) j) (N (T · |>.X) j) ≤ ε := 
    (side_le (fun l => (T l).Y.row (t l)) (fun l => ((T l).torsion (𝒯 l)).row (t l)) (fun l => (T l).X.row (t l)) side j (U := N (fun l => (T l).torsion (𝒯 l)) j) (U' := N (T · |>.X) j)
      fun _ m => ⟨m, id⟩).trans few
  have last := inj (⨅ i, (N (T · |>.X) k).comap (u i)) fun i _ m => (Submodule.mem_iInf _).1 m i
  refine (Rk.triangle ..).trans (add_le_add (rk_iInf (U' := N (T · |>.X) k) u fun i => ?_) last)
  · refine (Rk.mono_left (Submodule.map_inf_le _)).trans ((Rk.triangle ..).trans ((add_le_add ((Rk.inf_inf ..).trans (add_le_add (into i) ((Rk.mono_left ?_).trans near))) old).trans_eq (by ring)))
    rintro _ ⟨v, m, rfl⟩; exact dies i v m

end FormsAsCovers.Summit.Prime.Pairs
