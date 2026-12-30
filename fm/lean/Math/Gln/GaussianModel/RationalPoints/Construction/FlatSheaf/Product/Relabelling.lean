import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.FiniteProductStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FlatStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product Finset Equiv
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {α : Type} [Fintype α] {g g' h : Perm Site}

namespace Product

@[simp] theorem copy_copy (F : Axis c) (g h) : (F.copy g).copy h = F.copy (h * g) := rfl
@[simp] theorem copy_one (F : Axis c) : F.copy 1 = F := rfl

def moved (V : Vars c) (g : Perm Site) : Vars c := (V.exists_copy fun F _ => IsCopy.copy F g).choose

theorem copy_moved (V : Vars c) (g) : V.Copy (moved V g) g (·.copy g) := (V.exists_copy fun F _ => IsCopy.copy F g).choose_spec

def relabel (g : Perm Site) (p : ShiftEquivariantMap U (Axis c → c.spectrum.N)) : ShiftEquivariantMap U (Axis c → c.spectrum.N) :=
  .pi fun F => (ShiftEquivariantMap.proj (M := fun _ => c.spectrum.N) (F.copy g⁻¹)).comp p

@[simp] theorem relabel_apply (p : ShiftEquivariantMap U (Axis c → c.spectrum.N)) (x F) : relabel g p x F = p x (F.copy g⁻¹) := rfl

def Carries (V V' : Vars c) (g : Perm Site) (x x' : Axis c → c.spectrum.N) : Prop := ∃ e, V.Copy V' g e ∧ ∀ F ∈ V.axes, x' (e F) = x F

theorem carries (V : Vars c) (g) (p : ShiftEquivariantMap U (Axis c → c.spectrum.N)) (x) : Carries V (moved V g) g (p x) (relabel g p x) := ⟨_, copy_moved V g, by simp⟩

namespace Carries
variable [c.spectrum.Growth] {V V' : Vars c} {x x' : Axis c → c.spectrum.N} {X Y : L.Sub ι} (k : Carries V V' g x x')
include k

theorem agree : V.Agree V' x x' (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) (perm g ·) := by
  obtain ⟨e, k, l⟩ := k
  have l := Vars.lift_congr (x := x' ∘ e) l
  have f : V.Fin (x' ∘ e) = V.Fin x := by simp only [Vars.Fin, l]
  have s {X Y : L.Sub ι} (h : V.IsFiniteDegreeSubquotient x X Y) : V.IsFiniteDegreeSubquotient (x' ∘ e) X Y := ⟨f ▸ h.1, f ▸ h.2, h.3, h.4⟩
  have a := k.agree (ι := ι) x'
  exact ⟨fun p => f ▸ a.fin p, fun p q => (a.deg p (f ▸ q)).trans (by simp only [Vars.deg, l]),
    fun p q r => (a.h0 p q (s r)).trans (by ext; simp only [Vars.h0, l]), fun p q r => (a.h1 p q (s r)).trans (by ext; simp only [Vars.h1, l]),
    fun p q r => (a.slopes p q (s r)).trans (by simp only [Vars.slopes, l])⟩

variable (s : V.IsFiniteDegreeSubquotient x X Y)
include s

theorem isSubbundlePair_perm : V'.IsFiniteDegreeSubquotient x' (perm g X) (perm g Y) :=
  ⟨(k.agree.fin ⟨s.1.1, s.3.trans s.4⟩).2 s.1, (k.agree.fin ⟨s.2.1, s.4⟩).2 s.2, (perm g).mono s.3, let ⟨_, k, _⟩ := k; by simpa [k.amb] using (perm g).mono s.4⟩

theorem deg : V'.deg x' (perm g X) = V.deg x X ∧ V'.deg x' (perm g Y) = V.deg x Y := ⟨k.agree.deg ⟨s.1.1, s.3.trans s.4⟩ s.1, k.agree.deg ⟨s.2.1, s.4⟩ s.2⟩
theorem h0 : V'.h0 x' (perm g X) (perm g Y) = V.h0 x X Y := k.agree.h0 ⟨s.1.1, s.3.trans s.4⟩ ⟨s.2.1, s.4⟩ s
theorem h1 : V'.h1 x' (perm g X) (perm g Y) = V.h1 x X Y := k.agree.h1 ⟨s.1.1, s.3.trans s.4⟩ ⟨s.2.1, s.4⟩ s
theorem slopes : V'.slopes x' (perm g X) (perm g Y) = V.slopes x X Y := k.agree.slopes ⟨s.1.1, s.3.trans s.4⟩ ⟨s.2.1, s.4⟩ s

end Carries
end Product

variable [c.spectrum.Growth]

namespace Piece
variable {P Q : Piece c U} {X Y : L.Sub ι} {S : Set Site}

def copy (P : Piece c U) (g : Perm Site) : Piece c U :=
  ⟨moved P.vars g, relabel g P.probe, perm g P.lo, perm g P.hi, P.form, fun x => (carries ..).isSubbundlePair_perm (P.subq x)⟩

theorem isCopy_copy (P : Piece c U) (g) : P.IsCopy (P.copy g) g := ⟨⟨_, copy_moved .., by simp [copy]⟩, rfl, rfl, rfl⟩

theorem Lies.isCopy (l : P.Lies S) (e : ∀ s ∈ S, h (g s) = g' s) : (P.copy g).IsCopy (P.copy g') h := by
  have a := copy_moved P.vars g
  have b := copy_moved P.vars g'
  refine ⟨⟨(·.copy (g' * g⁻¹)), ⟨by simp [copy, a.axes, b.axes, image_image, Function.comp_def], fun m => ?_, fun m => ?_⟩, by simp [copy]⟩,
    (On.congr (g := h * g) l.lo e).symm.trans (perm_mul ..), (On.congr (g := h * g) l.hi e).symm.trans (perm_mul ..), rfl⟩ <;>
    obtain ⟨F, n, rfl⟩ := mem_image.1 (a.axes ▸ m)
  · exact ⟨_, rfl, by rw [Axis.copy_sites]; rintro _ ⟨s, t, rfl⟩; simp [e s (l.1 (P.vars.sites_subset n t))]⟩
  · simp [copy, a.w_eq n, b.w_eq n]

namespace IsCopy

theorem pi {P Q : α → Piece c U} (k : ∀ a, (P a).IsCopy (Q a) g) (d : Separate P) (d' : Separate Q) : (pi d).IsCopy (pi d') g := by
  choose e v p using fun a => (k a).vars
  have this (F) : ∃ G, ∀ a, F ∈ (P a).vars.axes → G = e a F := by
    by_cases m : ∃ a, F ∈ (P a).vars.axes
    · exact m.elim fun a m => ⟨e a F, fun b n => by rw [d.disjoint.eq fun u => disjoint_left.1 (axes_disjoint u) m n]⟩
    · exact ⟨F, fun a n => (m ⟨a, n⟩).elim⟩
  choose E eq using this
  have mem {F} (m : F ∈ d.vars.axes) : ∃ a, F ∈ (P a).vars.axes := by simpa [d.axes] using m
  have im {a F} (m : F ∈ (P a).vars.axes) : e a F ∈ (Q a).vars.axes := (v a).axes ▸ mem_image_of_mem _ m
  refine ⟨⟨E, ⟨?_, fun m => ?_, fun m => ?_⟩, fun x F m => ?_⟩, by simp [Piece.pi, (k _).lo, (k _).hi], by simp [Piece.pi, (k _).hi], by simp [Piece.pi, (k _).form]⟩
  · simp only [Piece.pi, d.axes, d'.axes, biUnion_image, (v _).axes]
    exact biUnion_congr rfl fun a _ => image_congr fun F m => (eq F a m).symm
  all_goals obtain ⟨a, m⟩ := mem m; rw [eq _ a m]
  · exact (v a).copy m
  · exact (d'.le a (im m)).2.trans (((v a).w_eq m).trans (d.le a m).2.symm)
  · simpa [Piece.pi, productShiftEquivariantMap, d.sum_keep _ m, d'.sum_keep _ (im m)] using p a _ _ m

variable (k : P.IsCopy Q g)
include k

theorem carries (x) : Carries P.vars Q.vars g (P.probe x) (Q.probe x) := k.vars.imp fun _ h => ⟨h.1, h.2 x⟩
theorem bot : Q.bot = perm g (P.bot : L.Sub ι) := by simp [Piece.bot, k.lo]
theorem top : Q.top = perm g (P.top : L.Sub ι) := by simp [Piece.top, k.hi]

theorem has_iff : Q.Has (perm g X) ↔ P.Has X := by
  obtain ⟨e, v, -⟩ := k.vars
  have a : Q.bot ≤ perm g X ↔ P.bot ≤ X := by rw [k.bot, Emb.le_iff]
  have b : perm g X ≤ Q.top ↔ X ≤ P.top := by rw [k.top, Emb.le_iff]
  exact ⟨fun h => ⟨v.sh_iff.1 h.1, a.1 h.2, b.1 h.3⟩, fun h => ⟨v.sh_iff.2 h.1, a.2 h.2, b.2 h.3⟩⟩

theorem fin_iff : Q.Fin (perm g X) ↔ P.Fin X :=
  ⟨fun h => have a := k.has_iff.1 h.1; ⟨a, fun x => ((k.carries x).agree.fin ⟨a.1, a.le_ambient_pow⟩).1 (h.2 x)⟩,
    fun h => ⟨k.has_iff.2 h.1, fun x => ((k.carries x).isSubbundlePair_perm (h.isSubbundlePair_of_fin h le_rfl x)).1⟩⟩

theorem rk_eq (X : L.Sub ι) : Q.rk (perm g X) = P.rk X := by simp only [Piece.rk, k.bot, Emb.rk_eq]
theorem size_eq : Q.size = P.size := by simp [size, k.lo, k.hi]

theorem ht_eq (a : P.Fin X) (x) : Q.ht x (perm g X) = P.ht x X := by
  simp only [Piece.ht, k.rk_eq, k.bot, k.form, (k.carries x).deg (P.fin_bot.isSubbundlePair_of_fin a a.bot_le x)]

theorem h0_eq (a : P.Fin X) (b : P.Fin Y) (l : X ≤ Y) (x t) : Q.h0 x (perm g X) (perm g Y) t = P.h0 x X Y t := by
  simp only [Piece.h0, k.form, (k.carries x).h0 (a.isSubbundlePair_of_fin b l x)]

theorem h1_eq (a : P.Fin X) (b : P.Fin Y) (l : X ≤ Y) (x t) : Q.h1 x (perm g X) (perm g Y) t = P.h1 x X Y t := by
  simp only [Piece.h1, k.form, (k.carries x).h1 (a.isSubbundlePair_of_fin b l x)]

theorem price_pieceDegreeExcess_perm (a : P.Fin X) (x t) : Q.price x (perm g X) t = P.price x X t := by
  rw [price, k.bot, k.top, k.h0_eq a P.fin_top a.le_top, k.h1_eq P.fin_bot a a.bot_le, price]

end IsCopy
end Piece

@[reducible] def Member.copy (m : Member c U ι) (g : Perm Site) : Member c U ι where
  vars := moved m.vars g
  probe := relabel g m.probe
  bot := perm g m.bot
  top := perm g m.top
  T := m.T
  lo t := perm g (m.lo t)
  hi t := perm g (m.hi t)
  chern := m.chern
  χ := m.χ
  fills := m.fills.map (perm g ·)
  subq t x := (carries ..).isSubbundlePair_perm (m.subq t x)
  deg_eq t x := by simp only [(carries m.vars g m.probe x).deg (m.subq t x), Emb.rk_eq, m.deg_eq]
  memLp t x := (carries m.vars g m.probe x).slopes (m.subq t x) ▸ m.memLp t x

namespace Stages
variable {W W' : Stages c U I} {𝒰 : Ultrafilter I}

@[reducible] def copy (W : Stages c U I) (g : Perm Site) : Stages c U I where
  stage n := ⟨(W n).J, fun j => (W n j).copy g, (W n).weight, (W n).nonneg⟩
  sites := g '' W.sites
  countable := W.countable.image g
  subset n j := (copy_moved ..).sites.trans_subset (Set.image_mono (W.subset n j))
  on_lo n j := On.image (W.on_lo n j) g
  on_hi n j := On.image (W.on_hi n j) g

theorem IsFlat.copy [FiniteDimensional ℝ U] {B} (f : W.IsFlat 𝒰 B) (g) : (W.copy g).IsFlat 𝒰 B := by
  have s (n) (F : (W n).J → ℝ → ℝ) : (W.copy g n).sum (fun j => F j (W.copy g n j).size) = (W n).sum fun j => F j (W n j).size :=
    (W n).sum_congr fun j => congrArg _ ((W n j).isCopy_copy g).size_eq
  refine ⟨f.size.congr fun n => (s n fun _ t => t).symm,
    f.moments.imp fun _ f q p => (f q p).mono fun n ⟨E, e, b, o, m⟩ => ?_⟩
  have z (m : Member c U Unit) (t) : (m.copy g).size t = m.size t := by simp [Member.size]
  have v (m : Member c U Unit) (x t) : (m.copy g).var x t = m.var x t := by simp only [Member.var, (carries m.vars g m.probe x).slopes (m.subq t x)]
  refine ⟨⟨⟨E.M, fun m => (E.member m).copy g, E.weight, E.nonneg⟩, E.index, fun j => congrArg (·.copy g) (E.piece_eq j), E.weight_eq⟩,
    ⟨⟨fun x => by simpa only [Ensemble.var, v] using e.var x, fun x y => by simpa only [Ensemble.disc, Member.disc, z] using e.disc x y⟩, fun m => ?_, fun m => ?_,
      fun x => (s n fun j t => t * ((W n j).form x - E.chern j x) ^ 2).trans_le (e.centre x)⟩, by simpa only [Ensemble.size, z] using b,
      o, fun x => (s n fun j t => t * ((W n j).form x - o (E.index j).1 x) ^ 4).trans_le (m x)⟩
  · obtain ⟨r, u⟩ := (e.regular m).1.copy (copy_moved _ g)
    exact ⟨r, fun x y => by simpa [u, Function.comp_def] using (e.regular m).2 x y⟩
  · have o := e.on m
    exact ⟨(copy_moved ..).sites.trans_subset (Set.image_mono o.1), On.image o.2 g, On.image o.3 g, fun t => On.image (o.4 t) g, fun t => On.image (o.5 t) g⟩

protected structure Copy (W W' : Stages c U I) (g : Perm Site) where
  equiv (n) : (W' n).J ≃ (W n).J
  sites : W'.sites = g '' W.sites
  piece (n j) : (W n (equiv n j)).IsCopy (W' n j) g
  weight (n j) : (W' n).weight j = (W n).weight (equiv n j)

def toCopy (W : Stages c U I) (g) : W.Copy (W.copy g) g := ⟨fun _ => .refl _, rfl, fun n j => (W n j).isCopy_copy g, fun _ _ => rfl⟩

namespace Copy
variable (C : W.Copy W' g) {X : W.Family ι} {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

def push (X : W.Family ι) : W'.Family ι := fun n j => perm g (X n (C.equiv n j))

theorem sum_eq {n} {f : (W n).J → ℝ} {f'} (e : ∀ j, f' j = f (C.equiv n j)) : (W' n).sum f' = (W n).sum f :=
  Fintype.sum_equiv (C.equiv n) _ _ fun j => by rw [e, C.weight]

theorem has_iff : W'.Has (C.push X) ↔ W.Has X := by
  have o (A : L.Sub ι) : On W'.sites (perm g A) ↔ On W.sites A := by rw [C.sites, on_image_perm]
  exact ⟨fun h => ⟨fun n => (C.equiv n).surjective.forall.2 fun j => (C.piece n j).has_iff.1 (h.1 n j),
    fun n => (C.equiv n).surjective.forall.2 fun j => (o _).1 (h.2 n j)⟩, fun h => ⟨fun n j => (C.piece n j).has_iff.2 (h.1 ..), fun _ _ => (o _).2 (h.2 ..)⟩⟩

theorem fin_iff : W'.Fin (C.push X) ↔ W.Fin X :=
  ⟨fun h => .of (fun n => (C.equiv n).surjective.forall.2 fun j => (C.piece n j).fin_iff.1 (h.piece n j)) (C.has_iff.1 h.1).2,
    fun h => .of (fun n j => (C.piece n j).fin_iff.2 (h.piece ..)) (C.has_iff.2 h.1).2⟩

def limit (Λ : W.Limit 𝒰 k K) : W'.Limit 𝒰 k K where
  To X Y := ∃ A, C.push A = X ∧ Λ.To A Y
  has := by rintro _ _ _ _ ⟨A, rfl, t⟩; exact C.has_iff.2 t.has
  exists_lim {_ _ X} h := by
    obtain ⟨A, rfl⟩ : ∃ A, C.push A = X := ⟨fun n j => perm g⁻¹ (X n ((C.equiv n).symm j)), by funext n j; simp [push]⟩
    exact ⟨_, A, rfl, Λ.to_lim (C.has_iff.1 h)⟩
  exists_to Y := let ⟨A, t⟩ := Λ.exists_to Y; ⟨_, A, rfl, t⟩
  inf := by rintro _ _ _ _ _ _ ⟨A, rfl, s⟩ ⟨B, rfl, t⟩; exact ⟨_, by funext n j; simp [push], s.inf t⟩
  kmap f := by rintro ⟨A, rfl, t⟩; exact ⟨_, by funext n j; simp [push, (C.piece n j).bot], t.limit_scalarMap_sup_bot f⟩
  kcomap f := by rintro ⟨A, rfl, t⟩; exact ⟨_, by funext n j; simp [push, (C.piece n j).top], t.limit_scalarComap_inf_top f⟩
  tendsto_rk := by rintro _ _ _ _ ⟨A, rfl, t⟩; exact t.tendsto_rk.congr fun n => (C.sum_eq fun j => (C.piece n j).rk_eq _).symm

theorem to_limit {Λ : W.Limit 𝒰 k K} {Y} (t : Λ.To X Y) : (C.limit Λ).To (C.push X) Y := ⟨X, rfl, t⟩

theorem gives {Λ : W.Limit 𝒰 k K} {F} (G : Λ.Gives F) : (C.limit Λ).Gives F := by
  have price {ι : Type} [Finite ι] {X : W.Family ι} (f : W.Fin X) (n x t) : (W' n).price x (C.push X n) t = (W n).price x (X n) t :=
    C.sum_eq fun j => (C.piece n j).price_pieceDegreeExcess_perm (f.piece ..) x t
  refine ⟨⟨(C.limit Λ).tendsto_size, fun q p => (G.neutral.defect q p).mono fun n l x => (C.sum_eq fun j => ?_).trans_le (l x)⟩, ?_, fun Y => ?_, ?_⟩
  · have k := C.piece n j
    rw [k.lo, k.hi, k.h0_eq (Piece.fin_lo _) (Piece.fin_hi _) (Piece.lo_le_hi _), k.h1_eq (Piece.fin_lo _) (Piece.fin_hi _) (Piece.lo_le_hi _)]
  · rintro _ _ _ _ x _ ⟨A, rfl, t⟩ f l
    exact G.ht_le t (C.fin_iff.1 f) (l.mono fun n => (C.sum_eq fun j => (C.piece n j).ht_eq ((C.fin_iff.1 f).piece ..) x).ge.trans)
  · obtain ⟨X, t, f, b⟩ := G.exists_best Y
    exact ⟨_, C.to_limit t, C.fin_iff.2 f, by simpa only [BestOn, price f] using b⟩
  · rintro _ _ _ _ _ _ x ⟨A, rfl, s⟩ ⟨B, rfl, t⟩ a b u v l r
    rw [fin_iff] at a b
    have l : A ≤ B := fun n => (C.equiv n).surjective.forall.2 fun j => (perm g).le_iff.1 (l n j)
    exact (G.tendsto_h0 s t a b (by simpa only [Best, price a] using u) (by simpa only [Best, price b] using v) l r).congr fun n =>
      (C.sum_eq fun j => (C.piece n j).h0_eq (a.piece ..) (b.piece ..) (l n _) x r).symm

end Copy
end Stages
end GaussianFoundations.Points.Construction.Flat
