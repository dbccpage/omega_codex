import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SumWithFreeSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Union

section
variable {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {π S : V →ₗ[Kᵐᵒᵖ] V} {G G' : Submodule Kᵐᵒᵖ V} {δ : ℝ}

structure Close (π S : V →ₗ[Kᵐᵒᵖ] V) (G G' : Submodule Kᵐᵒᵖ V) (δ : ℝ) : Prop extends IsSection π G' S where
  idem (v) : π (π v) = π v
  onto : xs π.range (G.map π) ≤ δ
  onto' : xs π.range (G'.map π) ≤ δ
  into : xs (G' ⊓ π.ker) ⊥ ≤ δ
  le : xs G G' ≤ δ

variable [Module.Finite Kᵐᵒᵖ V]

theorem excess_pi_const (κ : Type) [Fintype κ] (A B : Submodule Kᵐᵒᵖ V) : xs (.pi .univ fun _ : κ => A) (.pi .univ fun _ => B) = Fintype.card κ * xs A B := by simp [relLength_pi₂]

theorem Close.pow (h : Close π S G G' δ) (κ : Type) [Fintype κ] :
    Close (π.compLeft κ) (S.compLeft κ) (.pi .univ fun _ => G) (.pi .univ fun _ => G') (Fintype.card κ * δ) := by
  have key {A B : Submodule Kᵐᵒᵖ V} (l : xs A B ≤ δ) := (excess_pi_const κ A B).trans_le (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))
  have onto {G : Submodule Kᵐᵒᵖ V} (l : xs π.range (G.map π) ≤ δ) : xs (π.compLeft κ).range (.map (π.compLeft κ) (.pi .univ fun _ => G)) ≤ Fintype.card κ * δ := by
    refine (key l).trans' (relLength_mono₂ (fun _ ⟨v, e⟩ j _ => ⟨v j, congrFun e j⟩) fun v m => ?_)
    choose w a e using (m · trivial)
    exact ⟨w, fun j _ => a j, funext e⟩
  exact ⟨⟨fun _ _ _ => h.mem _, fun z => funext fun j => h.ker (congrFun z j), fun ⟨w, m, e⟩ => funext fun j => h.lift ⟨w j, m j trivial, congrFun e j⟩⟩,
    fun _ => funext fun _ => h.idem _, onto h.onto, onto h.onto', (key h.into).trans' (relLength_mono₂ (fun _ m j k => ⟨m.1 j k, congrFun m.2 j⟩) Submodule.pi_univ_bot.le), key h.le⟩

theorem Close.fills (h : Close π S G G' δ) (A : Submodule Kᵐᵒᵖ V) : xs (A.map π) ((G ⊓ A).map π) ≤ 4 * δ + stray S A := by
  have one := relLength_triangle₂ (A.map π) ((G' ⊓ A).map π) ((G ⊓ A).map π)
  grw [relLength_map_le₂ π (G' ⊓ A), relLength_inf_le₂, relLength_eq_zero_of_le (inf_le_right (a := G')), relLength_mono₂ (inf_le_left (a := G')) le_rfl, h.toIsSection.fills] at one
  have two : xs (G'.map π) ⊥ = _ := (relLength_map_left ..).trans (relLength_eq_sub_inf G' π.ker)
  have three := relLength_map_le₂ π G ⊥
  rw [Submodule.map_bot] at three
  linarith [relLength_eq_sub_inf G' G, inf_comm G G' ▸ relLength_eq_sub_inf G G', h.onto, h.onto', h.into, h.le, relLength_of_le₂ (π.map_le_range (p := G)), relLength_mono₂ (π.map_le_range (p := G')) (le_refl ⊥)]

theorem Close.graph (h : Close π S G G' δ) (A : Submodule Kᵐᵒᵖ V) : xs (G ⊓ A.comap π) A ≤ 4 * δ + stray S A := by
  grw [relLength_triangle₂ _ (G' ⊓ A.comap π), h.toIsSection.graph h.idem, relLength_inf_le₂, relLength_eq_zero_of_le (inf_le_right (a := G)), relLength_mono₂ (inf_le_left (a := G)) le_rfl]
  linarith [h.le, h.into, relLength_nonneg G G']

end

variable {P ι : Type} [Divisors P] {d R : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {δ : ℝ} {W : Stage F} {𝒟 : Family W} {e e' g : Point}

abbrev Still (W : Stage F) := ∀ n, W.M n ⟶ W.M n

namespace Still

variable (f : Still W)

def endo : W.Endo 0 := ⟨0, Frame.tiny_zero.congr, fun n => still (f n)⟩

def pow (m : Mult ι) : Still (W.pow m) := fun n => ⟨fun a => ModuleCat.ofHom (((f n).app a).hom.compLeft _), fun a b x =>
  ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => congr($((f n).comm a b x) (v j)))⟩

theorem endo_pow (m) : f.endo.pow m = (f.pow m).endo := rfl

theorem push_apply (N n a) : (f.endo.push N n).1 a = ((N n).1 a).map ((f n).app a).hom := still_map ..

theorem pull_apply (N n a) : (f.endo.pull N n).1 a = ((N n).1 a).comap ((f n).app a).hom :=
  (Shifted.comap_apply (still (f n)) (add_zero a) _).trans (by rw [still_app])

theorem power_excess_map_eq_comap (g I J) : exc g (f.endo.map I) J = exc g I (f.endo.comap J) := by
  simpa using Endo.endo_excess_map_eq_comap (u := f.endo) (funext fun n => (F.deg_zero n).symm) g I J

end Still

theorem excess_principal_le_of_eventually {N A : W.Sub} (h : ∀ᶠ n in F.𝒰, xs ((N n).1 (F.deg g n)) ((A n).1 _) ≤ δ * W.unit n) : exc g (.principal N) (.principal A) ≤ δ :=
  le_of_tendsto (tendsto_excess₂ ..) (h.mono fun n => (div_le_iff₀ (W.pos n)).2)

structure Splits (π : Still W) (Λ : ℕ → Still W) (R : ℕ) : Prop where
  idem (n) (a : Deg H) : IsConvex a.1 → ∀ v, (π n).app a ((π n).app a v) = (π n).app a v
  separate : ∀ᶠ n in F.𝒰, ∃ (z : ℕ → ℤ) (m : ℤ), m ≠ 0 ∧ ∀ a : Deg H, IsConvex a.1 → ∀ v, ∑ l ∈ .range (R + 1), z l • (Λ l n).app a v = m • (π n).app a v

def side (π : Still W) : Bool → Still W | false => π | true => fun n => 𝟙 _ - π n

def move (z : W.Scalar e) (f : Still W) : W.Endo e := ⟨_, (zero_add e).subst (motive := (F.Near · _)) (f.endo.comp z.endo).near, (f.endo.comp z.endo).u⟩

theorem map_move (z : W.Scalar e) (f I) : (move z f).map I = z.endo.map (f.endo.map I) := f.endo.map_comp z.endo I

namespace Splits

variable {π : Still W} {Λ : ℕ → Still W} (h : Splits π Λ R)
include h

theorem pow (m) : Splits (π.pow m) (Λ · |>.pow m) R :=
  ⟨fun n a c _ => funext fun _ => h.idem n a c _, h.separate.mono fun _ ⟨z, m, p, k⟩ => ⟨z, m, p, fun a c v => funext fun j => (Finset.sum_apply ..).trans (k a c (v j))⟩⟩

theorem sits (g I) : Sits g (π.endo.map I) (⨆ l : Fin (R + 1), (Λ l).endo.map I) := by
  refine .of_frequently (frequently_image _ ((eventually_mem I).frequently.mono fun N m => .mono (J := .principal (Finset.univ.sup fun l : Fin (R + 1) => (Λ l).endo.push N))
    (excess_principal_le_of_eventually (h.separate.mono fun n ⟨z, m, p, k⟩ => (relLength_eq_zero_of_le ?_).trans_le (zero_mul _).ge)) le_rfl ?_))
  · rw [π.push_apply]; rintro _ ⟨v, i, rfl⟩
    have u : IsUnit (m : (W.Y n).Cᵐᵒᵖ) := by simpa using (Int.cast_ne_zero.2 p).isUnit.map (algebraMap ℚ (W.Y n).Cᵐᵒᵖ)
    rw [← Submodule.smul_mem_iff_of_isUnit _ u, Int.cast_smul_eq_zsmul, ← k _ (F.convex_deg ..), Finset.sum_range]
    exact sum_mem fun l m => zsmul_mem (Finset.le_sup (f := fun l : Fin (R + 1) => (Λ l).endo.push N) m n _ (((Λ l).push_apply ..).ge ⟨v, i, rfl⟩)) _
  · exact Order.Ideal.principal_le_iff.2 ((Order.Ideal.finsetSup_mem_iff _).2 fun l _ => le_iSup (fun l : Fin (R + 1) => (Λ l).endo.map I) l (mem_image _ m))

def bridge (z : ℕ → W.Scalar e) (unit : (z R).IsFixed) (mul : ∀ l ≤ R, (z (R + l)).mul (z (R - l)) = (z R).mul (z R)) (fine : 𝒟.IsFine)
    (one : ∀ c, 𝒟.Op (side π c).endo) (two : ∀ l, 𝒟.Op (move (z (R + l)) (Λ l))) (G : W.Sub) : Bridge 𝒟 (R + 1) e :=
  have add c n a v : (side π c n).app a v + (side π (!c) n).app a v = v := by cases c; exacts [add_sub_cancel _ v, sub_add_cancel v _]
  have other c I : (side π c).endo.map I ≤ I ⊔ (side π !c).endo.map I := (image_le _).2 fun N m => ⟨N, m, _, mem_image _ m, fun n a => by
    change _ ≤ _ ⊔ _; rw [Still.push_apply, Still.push_apply]; rintro _ ⟨v, m, rfl⟩
    exact (eq_sub_of_add_eq (add c n a v)).substr (Submodule.sub_mem_sup m ⟨v, m, rfl⟩)⟩
  { G, other
    π c := (side π c).endo
    γ := Fin.cons (z R).endo fun l => move (z (R + l)) (Λ l)
    op_π := one
    op_γ := Fin.cases (fine.scalar _) (two ·)
    split c I N m := ⟨_, mem_image _ m, _, mem_image _ m, fun n a v m =>
      Submodule.mem_sup.2 ⟨_, (Still.push_apply ..).ge ⟨v, m, rfl⟩, _, (Still.push_apply ..).ge ⟨v, m, rfl⟩, add ..⟩⟩
    orth c g I := by
      refine Sits.mono ?_ ((side π c).endo.gc.monotone_l ((side π !c).endo.gc.monotone_l (le_top (a := I)))) le_rfl
      rw [← Order.Ideal.principal_top, ← Order.Ideal.principal_bot, Endo.map_principal, Endo.map_principal]
      refine excess_principal_le_of_eventually (.of_forall fun n => (relLength_eq_zero_of_le ?_).trans_le (zero_mul _).ge)
      rw [Still.push_apply, Still.push_apply]; rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
      have k := sub_eq_zero.2 (h.idem n _ (F.convex_deg g n) v).symm
      cases c; exacts [(map_sub ((π n).app _).hom v _).trans k, k]
    x := z R
    fixed := unit
    first _ := rfl
    separate c {g I} _ t := by
      generalize span t I = J
      let γ : Fin (R + 2) → W.Endo e := Fin.cons (z R).endo fun l => move (z (R + l)) (Λ l)
      have s : Sits (g + t) ((side π c).endo.map J) (J ⊔ ⨆ l : Fin (R + 1), (Λ l).endo.map J) := by
        cases c; exacts [(h.sits ..).mono le_rfl le_sup_right, ((Sits.of_le le_rfl).sup (h.sits ..)).mono (other true J) le_rfl]
      refine (Sits.mono (((z R).excess_scalar_map_le ..).trans (((z R).excess_scalar_map_le ..).trans s)) le_rfl ?_).eq
      simp only [(z R).endo.gc.l_sup, (z R).endo.gc.l_iSup]
      refine sup_le ((map_le_span ..).trans (span_mono _ (le_iSup (γ · |>.map J) 0))) (iSup_le fun l => ?_)
      rw [← Scalar.map_mul, ← mul l l.is_le, Scalar.map_mul, ← map_move (z (R + l))]
      exact (map_le_span ..).trans (span_mono _ (le_iSup (γ · |>.map J) l.succ)) }

end Splits

theorem iSup_pad {α : Type} [CompleteLattice α] {R'} (l : R ≤ R') (f : Fin (R + 1) → α) : ⨆ i : Fin (R' + 1), f (.ofNat _ i) = ⨆ i, f i :=
  Function.Surjective.iSup_comp (fun i => ⟨i.castLE (Nat.succ_le_succ l), by simp⟩) f

def pad (b : Bridge 𝒟 R e) {R'} (l : R ≤ R') : Bridge 𝒟 R' e :=
  { b with γ i := b.γ (.ofNat _ i), op_γ _ := b.op_γ _, first := b.first, separate c _ I h t := by rw [iSup_pad l (b.γ · |>.map _)]; exact b.separate c h t }

theorem moved_pad (b : Bridge 𝒟 R e) {R'} (l : R ≤ R') : (pad b l).moved = b.moved := funext fun I => congrArg (· ⊔ 𝒟.bot) (iSup_pad l (b.γ · |>.map I))

def Generates (g : Point) (I : W.Part) : Prop := W.plain.Def g I ∧ ∀ t, Sits (g + t) I (span t I)

theorem Generates.map {I : W.Part} (h : Generates g I) (u : W.Endo e) (z : e .slow = 0) : Generates (g + e) (u.map I) := ⟨h.1.plain_map u z, fun t => by
  rw [← Endo.map_span, add_right_comm]; exact ((h.1.add t).tame.excess_endo_map_le_of_isTame (h.1.tame.span h.1.has t) (h.1.has.add t) u).trans (h.2 t)⟩

theorem Generates.iSup {κ : Type} [Nonempty κ] {I : κ → W.Part} (h : ∀ k, Generates g (I k)) : Generates g (⨆ k, I k) :=
  ⟨.iSup (h · |>.1), fun t => .iSup_le fun k => ((h k).2 t).mono le_rfl (span_mono _ (le_iSup I k))⟩

theorem respects (b : Bridge 𝒟 R e) {R'} (l : R ≤ R') (fine : 𝒟.IsFine) (roof : 𝒟.Def g b.roof) (map : ∀ c g I J, exc g ((b.π c).map I) J = exc g I ((b.π c).comap J)) {J N}
    (port : Sits g ((b.π false).map J) J) (move : exc (g + e) (b.moved J) (b.x.endo.map J ⊔ 𝒟.bot) ≤ δ) (near : gap g J (N ⊔ 𝒟.bot) ≤ δ)
    (fills : ∀ c, exc g ((b.π c).map N) ((b.π c).map (.principal b.G ⊓ N)) ≤ δ) (graph : ∀ c, exc g (.principal b.G ⊓ (b.π c).comap 𝒟.bot) 𝒟.bot ≤ δ)
    (more : ∀ u : ℚ≥0, R' * u ≤ e .fast → ∀ t, e + Dir.fast.by u = t → Part.size (⨆ i, (b.γ i).map (.principal b.G)) (g + t) ≤ Part.size (.principal b.G) g + δ ∧
      ∀ x : W.Scalar t, (∀ n, IsUnit (x.1 n).1) → Part.size (.principal b.G) g ≤ (x.endo.map (.principal b.G)).size (g + t) + δ ∧
        ∀ c, exc g ((b.π c).map (.principal b.G)) 𝒟.bot ≤ exc (g + t) (x.endo.map ((b.π c).map (.principal b.G))) 𝒟.bot + δ) : (pad b l).Respects g J (4 * δ) := by
  have z := (gap_nonneg ..).trans near
  have keeps c : 𝒟.bot ≤ (b.π c).comap 𝒟.bot := (b.π c).gc.le_u (((b.π c).map_principal _).trans_le (Order.Ideal.principal_le_iff.2 (fine.keeps (b.op_π c))))
  have later c {u : ℚ≥0} (l : R' * u ≤ e .fast) : exc (g + e + Dir.fast.by u) (b.moved b.roof ⊓ (b.π c).comap 𝒟.bot) 𝒟.bot ≤ 4 * δ := by
    obtain ⟨x, unit, first⟩ : ∃ x : W.Scalar (e + Dir.fast.by u), (∀ n, IsUnit (x.1 n).1) ∧ x.endo.map (.principal b.G) ≤ ⨆ i, (b.γ i).map (.principal b.G) :=
      let ⟨y, k⟩ := W.exists_central (F.convex_deg (Dir.fast.by u))
      ⟨b.x.mul ⟨y.z, y.mem⟩, fun n => (k n).mul (b.fixed.isUnit n), (Scalar.map_mul ..).trans_le ((Scalar.map_le _ _).trans (le_iSup_of_le 0 (b.first _).ge))⟩
    obtain ⟨sum, more⟩ := more u l _ rfl
    obtain ⟨inj, ker⟩ := more x unit
    specialize graph c; specialize ker c
    have le : b.moved b.roof ≤ (⨆ i, (b.γ i).map (.principal b.G)) ⊔ 𝒟.bot := sup_le (iSup_le fun i => (b.γ i).gc.l_sup.trans_le (sup_le_sup (le_iSup_of_le i le_rfl)
      (((b.γ i).map_principal _).trans_le (Order.Ideal.principal_le_iff.2 (fine.keeps (b.op_γ i)))))) le_sup_right
    generalize ⨆ i, (b.γ i).map (.principal b.G) = Z at *
    generalize Order.Ideal.principal b.G = G at *
    have key g I : exc g (I ⊓ (b.π c).comap 𝒟.bot) 𝒟.bot = exc g I 𝒟.bot - exc g ((b.π c).map I) 𝒟.bot := by
      rw [map, eq_sub_iff_add_eq', ← excess_inf_right₂, inf_of_le_right (keeps c)]
    grw [add_assoc, excess_mono₂ (inf_le_inf_right _ le) le_rfl, key, excess_sup_self₂]
    rw [key] at graph; rw [← Scalar.map_comm] at ker
    linarith [excess_triangle₃ (g + (e + Dir.fast.by u)) Z (x.endo.map G) 𝒟.bot, excess_eq_size_sub_size_of_le first (g + (e + Dir.fast.by u)),
      (excess_mono₂ le_rfl (x.map_le _) _).trans (x.excess_scalar_map_le g G 𝒟.bot),
      excess_mono₂ ((b.π c).gc.monotone_l (le_sup_of_le_left (b := 𝒟.bot) first)) (le_refl 𝒟.bot) (g + (e + Dir.fast.by u))]
  refine ⟨roof, fun c => le_trans (b := 0) ?_ (by linarith), moved_pad b l ▸ move.trans (by linarith),
    fun c => show exc g ((b.π c).map J) ((b.π c).map (b.roof ⊓ J) ⊔ 𝒟.bot) ≤ _ from ?_, fun c => by rw [moved_pad]; simpa using! later c (u := 0) (by simp), fun c u m => ?_⟩
  · cases c; exacts [port, ((Sits.of_le le_rfl).sup_le port).mono (b.other true J) le_rfl]
  · have one := (excess_mono₂ le_rfl ((b.π c).gc.le_u (le_sup_left (b := 𝒟.bot))) g).trans (excess_inf_inf_le₂ g (.principal b.G) N b.roof J)
    rw [← map, excess_eq_zero_of_le (J := b.roof) le_sup_left] at one
    grw [map, excess_triangle₃ g J (N ⊔ 𝒟.bot), excess_sup_left_le, excess_eq_zero_of_le ((keeps c).trans ((b.π c).gc.monotone_u le_sup_right)), ← map,
      excess_triangle₃ g ((b.π c).map N) ((b.π c).map (.principal b.G ⊓ N)), one, fills, excess_mono₂ (le_sup_left (a := N) (b := 𝒟.bot)) (le_refl J)]
    rw [gap] at near; linarith
  · rw [moved_pad]; exact (later c m).trans' (excess_mono₂ (inf_le_inf_right _ (sup_le (span_le ..) le_sup_right)) le_rfl _)

end FormsAsCovers.Summit.Products.Bridges
