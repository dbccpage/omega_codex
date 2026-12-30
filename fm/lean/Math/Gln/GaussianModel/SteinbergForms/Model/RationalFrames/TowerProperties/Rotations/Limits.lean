import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.Defs
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.TowerLimit
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.Main

namespace SteinbergForms.Rotation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' I : Type} [MulAction G P] [MulAction G P'] {Q : Finset G}
  {E E₁ E' α β β₁ φ : Cell G} {n ε : ℝ} {S : Variety Ω G P} {S' : Variety Ω' G P'}

theorem turnsFor_of_rel {l : Filter I} [l.NeBot] (R : (I → Ω.Sub Unit) → Ω'.Sub Unit → Prop) {T : I → Fin 4 → Frame Ω G P} {T' : Fin 4 → Frame Ω' G P'}
    {r : I → Width} {x : I → P} {x' U Z U' Z'}
    (h : ∀ i, TurnsFor (T i) (x i) Q (r i • E) (r i • E₁) (r i • E') (r i • α) (r i • β) (r i • β₁) (r i • φ) n ε (U i) (Z i)) (u : R U U') (z : R Z Z')
    (inf : ∀ {X Y X' Y'}, R X X' → R Y Y' → R (fun i => X i ⊓ Y i) (X' ⊓ Y')) (sup : ∀ {X Y X' Y'}, R X X' → R Y Y' → R (fun i => X i ⊔ Y i) (X' ⊔ Y'))
    (lim : ∀ {X Y X' Y'}, R X X' → R Y Y' → Tendsto (fun i => exc (X i) (Y i)) l (𝓝 (exc X' Y')))
    (K : ∀ a ψ, R (fun i => (T i a).K (x i) (r i • ψ)) ((T' a).K x' ψ))
    (D : ∀ a ≠ 0, ∀ ψ : Cell G, ψ.peak ≤ α.peak ⊔ β₁.peak → R (fun i => (T i 0).D (T i a) (r i • ψ)) ((T' 0).D (T' a) ψ)) :
    TurnsFor T' x' Q E E₁ E' α β β₁ φ n ε U' Z' := by
  have N : R (fun i => ⨅ a, (T i a).space) (⨅ a, (T' a).space) := by
    simpa only [iInf_eq_four, Cell.scale_zero, K_zero] using inf (inf (K 1 0) (K 2 0)) (inf (K 3 0) (K 0 0))
  have M := sup (inf N z) (inf N (D 3 nofun α le_sup_left))
  exact exists_le_of_tendsto ((lim M (sup (sup (K 0 E) (K 1 β)) (K 2 β))).add
    ((lim (inf (inf N u) (K 0 E')) (sup M (sup (sup (K 0 E) (K 1 β)) (K 2 φ)))).div_const n))
    (fun g => (lim (sup (inf N u) M) (sup (sup (inf N (K 0 E₁)) (inf N (K 1 (β₁.about g)))) (inf N (D 2 nofun (β₁.about g) (by simp))))).const_mul (1 + ε))
    (.of_forall fun i => by simp only [Cell.scale_about]; exact h i)

theorem turns_limit {𝒰 : Ultrafilter I} {T : I → Fin 4 → Frame Ω G P} {T' : Fin 4 → Frame (FieldUltrapower 𝒰 Ω) G (I → P)} {r : I → Width} (m : ∀ i a, T i a ∈ S.frames)
    (l : ∀ a, IsLim r (T · a) (T' a)) (d : Pairwise fun a b => Disjoint (T' a).sites (T' b).sites) (w : ∀ a, S.bound • (α.peak ⊔ β₁.peak) ≤ (T' a).width)
    (h : ∀ i x, Turns (T i) x Q (r i • E) (r i • E₁) (r i • E') (r i • α) (r i • β) (r i • β₁) (r i • φ) n ε) (x) :
    Turns T' x Q E E₁ E' α β β₁ φ n ε := fun U Z oU oZ le => by
  obtain ⟨U, _, u, rfl⟩ := exists_ultralimit_on oU
  obtain ⟨Z, _, z, rfl⟩ := exists_ultralimit_on oZ
  have := (l 3).hasLim_space
  refine turnsFor_of_rel (l := 𝒰) (fun X Y => ∃ _ : HasLim X, ulim 𝒰 X = Y) (Z := fun i => Z i ⊓ (T i 3).space)
    (fun i => h i (x i) (On.mono (u i) (Set.compl_subset_compl.2 ((l 0).sites i))) (On.mono (Class.inf _ (z i)
      (On.compl (On.mono (on_space _) ((l 3).sites i)) (((d (by decide)).union_left (d (by decide))).union_left (d (by decide))))) (by gcongr <;> exact (l _).sites i)) inf_le_right)
    ⟨‹_›, rfl⟩ ⟨inferInstance, by rw [ultralimit_inf, ← (l 3).space, inf_eq_left.2 le]⟩ (fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by rw [ultralimit_inf, a, b]⟩)
    (fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by rw [ultralimit_sup, a, b]⟩) (fun ⟨_, a⟩ ⟨_, b⟩ => a ▸ b ▸ tendsto_exc_ultralimit ..)
    (fun a _ => ⟨(l a).hasLim_K .., ((l a).K ..).symm⟩) fun a ne ψ k => ?_
  replace w a := (smul_le_smul_of_nonneg_left k S.bound_pos.le).trans (w a)
  exact ⟨(l 0).hasLim_D (l a) _, ((l 0).D_eq (all := False) (fun _ => .refl S) (l a) (m · 0) (m · a) (d ne.symm) (w 0) (w a)).symm⟩

theorem turnsFor_generic (e : S.Ext S') {v : S'.Var} (c : v.const = e.emb.range) (r : ∀ x, v.Rational (e.pt x)) {T : Fin 4 → Frame Ω G P} (m : ∀ a, T a ∈ S.frames)
    (m' : ∀ a, e.frame (T a) ∈ v.frames) (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites) (h : ∀ x, Turns T x Q E E₁ E' α β β₁ φ n ε) {U Z}
    (u : v.field U) (z : v.field Z) (oU : On (T 0).sitesᶜ U) (oZ : On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z) (le : Z ≤ (e.frame (T 3)).space) :
    TurnsFor (fun a => e.frame (T a)) v.pt Q E E₁ E' α β β₁ φ n ε U Z := by
  have values {A : Ω'.Sub Unit} {R} (a : v.field A) (o : On R A) : ∃ X : P → Ω.Sub Unit, (∀ x, On R (X x)) ∧ ∃ Y, v.Values A Y ∧ ∀ x, Y (e.pt x) = e.emb (X x) := by
    obtain ⟨Y, y, k⟩ := v.exists_values a o
    choose X _ eq using fun x => c.le ((r x).adjoin_eq.le (k _).1)
    exact ⟨X, fun x => e.emb.on_iff.1 (eq x ▸ (k _).2), Y, y, fun x => (eq x).symm⟩
  have const (X : Ω.Sub Unit) := v.values_const (c.ge (e.emb.range_self X))
  obtain ⟨⟨U, oU, u⟩, Z, oZ, _, z, eq⟩ := And.intro (values u oU) (values z oZ)
  rw [e.space_eq (m 3)] at le
  exact turnsFor_of_rel (l := S.generic) (fun X A => ∃ Y, v.Values A Y ∧ ∀ x, Y (e.pt x) = e.emb (X x)) (T := fun _ => T) (r := fun _ => 1) (x := fun x => x)
    (Z := (Z · ⊓ (T 3).space)) (fun x => by
      simp only [Cell.one_scale]
      exact h x (oU x) (Class.inf _ (oZ x) (On.compl (on_space _) (((d (by decide)).union_left (d (by decide))).union_left (d (by decide))))) inf_le_right)
    u ⟨_, inf_eq_left.2 le ▸ z.inf (const (T 3).space), by simp [eq]⟩ (fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.inf b, by simp [x, y]⟩)
    (fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.sup b, by simp [x, y]⟩) (fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ((v.tendsto_excess₂ a b).comp e.tendsto_generic).congr (by simp [x, y]))
    (fun a ψ => ⟨_, v.values_K (m' a) ψ, by simp [e.K_eq (m a)]⟩) fun a n ψ _ => ⟨_, e.D_eq (m 0) (m a) (d n.symm) ψ ▸ const ((T 0).D (T a) ψ), by
      simp [e.D_eq (m 0) (m a) (d n.symm)]⟩

open SteinbergRankThree (AdicField)

theorem _root_.SteinbergForms.Model.Tower.rotates [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [HasLabels K] {X : Variety K 𝔾 Lam.Point}
    (Λ : Model.Tower X) (lam : X.frames = Lam.frames K) : Rotates Λ.v (.range LeafGroup.toTranslationGroup) := by
  obtain ⟨W, o, b, ne, V, nhd, C, h⟩ := exists_turns
  let F := {U | ∃ T : ℕ → Lam.Framing K, (∀ i, (T i).label.window = W) ∧ IsLim (𝒰 := hyperfilter ℕ) Model.ratio (T · |>.frame) U}
  have mem {U} : U ∈ F → U ∈ Λ.L.frames := fun ⟨T, _, l⟩ => Λ.limits.ge ⟨_, fun i => X.subset_full (lam.ge (T i).frame_mem), l⟩
  refine ⟨V, nhd, Λ.up.frame '' F, Set.image_subset_iff.2 fun _ m => Λ.mem_frames (mem m), fun ⟨R, r, w, bad⟩ => ?_, fun {i s t τ} p ps st tτ => ?_⟩
  · have p : Width.Pos fun _ => max w 1 := fun _ => by positivity
    obtain ⟨ρ, q, k⟩ := Lam.Wronskian.exists_sized (fun _ : Unit => p) o b ne
    obtain ⟨A, a, inf, d⟩ := Copying.exists_infinite r
    choose T window sized using fun i => show ∃ T : Lam.Framing K, T.label.window = W ∧ Lam.Wronskian.Sized ρ _ _ T.frame from
      let ⟨L, e, h⟩ := k K (Model.one_le_ratio i) ⟨a, inf⟩; let ⟨q, T, h⟩ := h (); ⟨⟨L, _, q, T⟩, e, h⟩
    obtain ⟨U, l, width, rfl⟩ := exists_isLim (hyperfilter ℕ) p (sized · |>.width) a (sized · |>.sites) q (.of_forall (sized · |>.rank))
    have m : U ∈ F := ⟨T, window, l⟩
    exact bad _ (Λ.mem_frames (mem m)) (Λ.up.sites_eq (mem m) ▸ d.symm) (by simp [Λ.up.width_eq (mem m), width]) ⟨U, m, rfl⟩
  refine ⟨C • τ ⊔ X.bound • τ, (h p ps st tτ).imp fun c => .imp_right fun h T α β β₁ φ ε k d z box lβ lα lφ e => ?_⟩
  choose U m eq using (k · |>.1)
  obtain rfl := funext eq
  have l a := mem (m a)
  choose T window lim using m
  simp only [Λ.up.width_eq (l _), Λ.up.sites_eq (l _), sup_le_iff] at k d
  have width j a {w} (l : (U a).width ≤ w) := ((lim a).width j).trans_le (mul_le_mul_of_nonneg_left l (Model.ratio_pos j).le)
  refine (h ((U 1).width ⊔ (U 2).width) z box lβ.1 lβ.2 e).imp fun Q => .imp_right <| .imp fun V' => .imp_right fun h E E₁ E' z box lE box' A Z a z' oA oZ => ?_
  simp only [Λ.up.sites_eq (l _)] at oA oZ
  exact turnsFor_generic Λ.up Λ.faithful.const_eq Λ.rational l (Λ.mem_frames <| l ·) d (turns_limit (S := X) (T := fun j a => (T a j).frame)
    (fun j a => lam.ge (T a j).frame_mem) lim d (fun a => (smul_le_smul_of_nonneg_left (sup_le lα.2 lβ.2) X.bound_pos.le).trans (k a).2.2) fun j =>
      h z box lE.1 lE.2 box' lα.1 lα.2 lφ.1 lφ.2 ⟨(T · j), fun a b n => (lim a).disjoint (lim b) (d n) j⟩ (Model.ratio_pos j)
        (fun a => ⟨(window a j).ge, ((Model.ratio_pos j).smul_mul_le.2 (k a).2.1).trans ((lim a).width j).ge⟩) (width j 1 le_sup_left) (width j 2 le_sup_right))
    a z' oA oZ

end SteinbergForms.Rotation
