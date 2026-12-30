import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.TorsionFreeQuotient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d} {η : ℝ≥0∞}

theorem through {T} (U) (l : X.row b ≤ Y.row b) (k : X.row b ≤ T) : Rk (Y.row b) T ≤ cokernelRank X a b s + (kern U Y a b s + Rk (U.row a) (T.comap (V.act a b s).hom)) := by
  refine (Rk.triangle _ (Y.row b ⊓ ((V.act a b s).hom.range ⊔ X.row b)) _).trans (add_le_add ((Rk.self_inf ..).trans_le (Rk.mono_left le_top)) ?_)
  rw [← inf_sup_assoc_of_le _ l, inf_comm]
  exact (Rk.sup_le_add ..).trans ((add_le_of_nonpos_right (Rk.eq_zero k).le).trans ((Rk.comap_comap ..).ge.trans (Rk.triangle ..)))

theorem cokernelRank_mono (l : X.row b ≤ Y.row b) : cokernelRank Y a b s ≤ cokernelRank X a b s := Rk.anti_right (sup_le_sup_left l _)

def grown (Y : Generic.Part V) (𝓡 : Set (Deg H)) : Generic.Part V := ⟨fun a => ⨆ c ∈ 𝓡, ⨆ s ∈ 𝕐.all.deg H (a - c), (Y.row c).map (V.act c a s).hom, fun _ b t k =>
  iSup₂_le fun c i => iSup₂_le fun _ m => Submodule.map_le_iff_le_comap.1 <| le_iSup₂_of_le c i <| le_iSup₂_of_le _ (mul_mem_sub m k) <| by rw [act_comp V m b t, ModuleCat.hom_comp, Submodule.map_comp]⟩

theorem le_grown (i : c ∈ 𝓡) : Y.row c ≤ (grown Y 𝓡).row c := le_iSup₂_of_le c i (le_iSup₂_of_le 1 (sub_self c ▸ SetLike.one_mem_graded _) (by simp))

theorem grown_le (l : ∀ c ∈ 𝓡, Y.row c ≤ U.row c) (a) : (grown Y 𝓡).row a ≤ U.row a := iSup₂_le fun c i => iSup₂_le fun _ m => Submodule.map_le_iff_le_comap.2 ((l c i).trans (U.keeps m))

def wide (U : Generic.Part V) (q v g : Deg H) (s t : 𝕐.all.Alg H) := hull {q + v} fun c => ((U.row (q + g)).map (V.act _ (q + g + v) s).hom).comap (V.act c _ t).hom

theorem le_wide (k : ∀ r ∈ 𝕐.all.deg H (q + v - a), ∃ y ∈ 𝕐.all.deg H (q + g - a), t * r = s * y) : U.row a ≤ (wide U q v g s t).row a := fun z l => mem_hull.2 <| forall_eq.2 fun r m =>
  let ⟨_, i, e⟩ := k r m; ⟨_, U.keeps i l, congr($((act_comp V i _ s).symm.trans ((congrArg _ e.symm).trans (act_comp V m _ t))) z)⟩

theorem kern_wide {j} (k : IsClean U a q) (mem : u.1 ∈ 𝕐.all.deg H v) (deg : t ∈ 𝕐.all.deg H g) (l : j ≤ n) (e : a + j • v = b) :
    kern U (wide U q (n • v) g (u.1 ^ n) t) a b (u.1 ^ j) ≤ (d + 1) * (Rk (V.act (q + g) (q + g + n • v) (u.1 ^ n)).hom.ker ⊥ + kern U U q (q + g) t) := by
  refine (k.le (Z' := (U.row _ ⊔ (V.act (q + g) (q + g + n • v) (u.1 ^ n)).hom.ker).comap (V.act q _ t).hom) fun s m z i => ?_).trans
    (mul_le_mul_right ((Rk.triangle ..).trans (add_le_add ((Rk.comap_le ..).trans ((Rk.self_sup ..).trans_le (Rk.anti_right bot_le))) le_rfl)) _)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' l
  have lies := SetLike.mul_mem_graded m (SetLike.pow_mem_graded p mem)
  have key := mem_hull.1 i _ rfl (s * u.1 ^ p) (by convert lies using 2; rw [← e]; module)
  change ((V.act _ _ t).hom ∘ₗ (V.act _ _ _).hom ∘ₗ (V.act a b _).hom) z ∈ Submodule.map _ _ at key
  rw [← LinearMap.comp_assoc, ← act_mul lies (by rw [← e]; module), ← act_mul (SetLike.pow_mem_graded j mem) e, ← mul_assoc t, mul_assoc, ← pow_add,
    show t * s * u.1 ^ (p + j) = _ from Subring.mem_center_iff.1 (pow_mem u.2 _) _, ← mul_assoc, act_mul m (add_sub_cancel ..), act_mul deg rfl] at key
  rw [← Submodule.comap_map_eq]; exact key

def IsTiny (h : Deg H) (n : ℕ) (g : Deg H) : Prop := Nef g ∧ Nef (h - n • g)

theorem IsTiny.gap (k : IsTiny h n g) (j : ℕ) (l : j ≤ n := by omega) : Nef (h - j • g) := (k.2.add (k.1.gap n j)).of

variable (X Y X' Y' h e x ζ ξ 𝓡 A η) in
structure Spreads : Prop where
  mem : ζ.1 ∈ 𝕐.all.deg H e
  le : ∀ c ∈ 𝓡, X.row c ≤ X'.row c ∧ Y.row c ≤ Y'.row c
  near : ∀ c ∈ 𝓡, ∀ j ≤ A, ∀ ⦃b⦄, c + j • e = b → letI f := (V.act c b (ζ.1 ^ j)).hom; Rk (Y.row c ⊓ (X'.row b).comap f) (X.row c) ≤ η ∧ Rk (Y'.row b) ((Y.row c).map f ⊔ X'.row b) ≤ η
  kills (a : Deg H) : Y'.row a ≤ (X'.row (a + x)).comap (V.act a _ ξ).hom
  clear ⦃a b : Deg H⦄ : Nef a → Nef (b - a) → Nef (A • (h + e) - b) →
    ∃ s : Fin (d + 1) → _, (∀ j, s j ∈ 𝕐.all.deg H (b - a)) ∧ Rk (⨅ j, (X'.row b).comap (V.act a b (s j)).hom) (X'.row a) ≤ η

theorem Spreads.mono {δ} (k : Spreads A X Y X' Y' e h x ξ ζ 𝓡 η) (l : η ≤ δ) : Spreads A X Y X' Y' e h x ξ ζ 𝓡 δ :=
  { k with near := fun c i j p _ e => (k.near c i j p e).imp l.trans' l.trans', clear := fun _ _ p q r => (k.clear p q r).imp fun _ => .imp_right l.trans' }

variable (V h v w u 𝓡 n A η) in
structure Ignores : Prop where
  mem : u.1 ∈ 𝕐.all.deg H v
  onto : ∀ c ∈ 𝓡, ∀ j ≤ A, Rk ⊤ (V.act (c + j • w) (c + j • w + j • v) (u.1 ^ j)).hom.range ≤ η
  den : letI q := A • (h + w); ∃ g, IsTiny h n g ∧ ∃ t ∈ 𝕐.all.deg H g, (∀ a, Nef (q - a) → ∀ r ∈ 𝕐.all.deg H (q + A • v - a), ∃ y ∈ 𝕐.all.deg H (q + g - a), t * r = u.1 ^ A * y) ∧
    Rk ⊤ (V.act q (q + g) t).hom.range ≤ η ∧ Rk (V.act (q + g) (q + g + A • v) (u.1 ^ A)).hom.ker ⊥ ≤ η

variable (X Y h g q x ξ c η) in
def SmallSectionAnnihilates : Prop := ∃ e, Nef (h - e) ∧ ∃ σ ∈ 𝕐.all.deg H e, ∃ s ∈ 𝕐.all.deg H g, ∃ y ∈ 𝕐.all.deg H (x + g - e), ξ.1 * s = y * σ ∧
  cokernelRank X c (c + g) s ≤ η ∧ Rk (Y.row c) (((nefHull X q).row (c + e)).comap (V.act c _ σ).hom) ≤ η

variable (d A) in
def last : ℕ := 2 * ((d + 1) * (A + 1))

end FormsAsCovers.Summit.Prime.Rays.Edge
