import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.DensePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.CompositumMaps

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Filter NumberField Finer
open GaussianFoundations (Lin World)
open Twin (π)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Total.Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S}

namespace Total.Hom
variable (f : T₀.Hom T)

open Classical in
def pull (u : T₀.P → ℝ) (p : T.P) : ℝ := if h : Over.val (f.surface.place (T.place p)) = 0 then 0 else u (f.exists_place p h).choose

theorem pull_cases (p : T.P) : (Over.val (T.place p)).comp f.surface.wide = 0 ∧ (∀ u, f.pull u p = 0) ∨
    ∃ q, (Over.val (T.place p)).comp f.surface.wide = Over.val (T₀.place q) ∧ (∀ u, f.pull u p = u q) ∧ majorant q ≤ majorant p ∧ weak q ≤ weak p := by
  rw [← f.surface.val_place]
  exact (em _).imp (fun z => ⟨z, fun _ => dite_eq_left z⟩) fun z => have k := (f.exists_place p z).choose_spec; ⟨_, congrArg _ k.1.symm, fun _ => dite_eq_right z, k.2⟩

theorem isPull : IsPull f.pull := by
  refine ⟨fun p => (f.pull_cases p).symm.imp (·.imp fun _ => (·.2.1)) And.right, fun {u} c => (T.places.convex_iff _).2 ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨Δ, k, l⟩ := T₀.places.inscribes c ε z
    refine ⟨_, k.comp f.surface.wide, fun p => ?_⟩
    obtain ⟨a, b⟩ | ⟨q, a, b, x, y⟩ := f.pull_cases p <;> simp only [a, b, k.toric.map_zero]
    · constructor <;> linarith [mul_pos z (majorant_pos p), mul_pos z (weak_pos p)]
    · constructor <;> nlinarith [l q]
  obtain ⟨M, z, l⟩ := c.isDivisor.exists_le
  refine ⟨M, fun p => ?_⟩
  obtain ⟨-, b⟩ | ⟨q, -, b, x, -⟩ := f.pull_cases p <;> rw [b]
  exacts [abs_zero.trans_le (mul_pos z (majorant_pos p)).le, (l q).trans (by gcongr)]

theorem val_exp (p ψ) : T.val p (f.surface.exp 𝓖 𝓗 ψ) = f.pull (T₀.val · ψ) p := by
  refine (congrArg (Over.val _) (f.surface.back_exp ψ)).trans ?_
  obtain ⟨a, b⟩ | ⟨q, a, b, -⟩ := f.pull_cases p <;> exact (DFunLike.congr_fun a _).trans (b (T₀.val · ψ)).symm

theorem ne_zero (p : T.Seen) : Over.val (f.surface.place (T.place p.1)) ≠ 0 := fun z =>
  p.2 (AddMonoidHom.ext fun φ => by simpa [Over.val] using DFunLike.congr_fun z (φ, 0))

def below (p : T.Seen) : T₀.P := (f.exists_place p.1 (f.ne_zero p)).choose

@[simp] theorem place_below (p) : T₀.place (f.below p) = f.surface.place (T.place p.1) := (f.exists_place p.1 (f.ne_zero p)).choose_spec.1

theorem below_le (p : T.Seen) : majorant (f.below p) ≤ majorant p ∧ weak (f.below p) ≤ weak p.1 := (f.exists_place p.1 (f.ne_zero p)).choose_spec.2

theorem pull_seen (u) (p : T.Seen) : f.pull u p.1 = u (f.below p) := dite_eq_right (f.ne_zero p)

theorem pulls ⦃u : T₀.P → ℝ⦄ (c : IsConvex u) : IsConvex (u ∘ f.below) := fun _ z =>
  ⟨_, f.isPull.convex c, fun p => by simpa [pull_seen] using (mul_pos z (majorant_pos p.1)).le⟩

theorem below_smul (g : Special n) (p) : f.below (g • p) = g • f.below p := T₀.places.injective <| by
  rw [T₀.moves.eq, place_below, place_below]; exact congrArg f.surface.place (T.moves.eq g p.1)

def twin (x : T.SeenTwin) : Twin T₀.under := ⟨fun i => f.below (x.at' i), by
  simp only [under, place_below]; exact congrArg (fun r => (r.1, r.2 ∘ f.surface.index)) x.1.same⟩

@[simp] theorem π_twin (i x) : π i (f.twin x) = f.below (x.at' i) := rfl

theorem twin_le (x : T.SeenTwin) : majorant (f.twin x) ≤ majorant x ∧ (f.twin x).weak ≤ x.1.weak :=
  ⟨Finset.sum_le_sum fun i _ => (f.below_le (x.at' i)).1, Finset.sum_le_sum fun i _ => (f.below_le (x.at' i)).2⟩

theorem pulls_twin ⦃u : Twin T₀.under → ℝ⦄ : IsConvex u → IsConvex (u ∘ f.twin) := fun (c : Twin.Cone u) => by
  induction c with
  | pull i c => exact fun _ z => ⟨_, Twin.convex (f.isPull.convex c) i, fun x =>
    (abs_eq_zero.2 (sub_eq_zero.2 (f.pull_seen _ (x.at' i)).symm)).trans_le (mul_pos z (majorant_pos x.1)).le⟩
  | add _ _ a b => exact Divisors.add_mem a b
  | smul z _ a => exact Divisors.smul_mem z a
  | sup _ _ a b => exact Divisors.sup_mem a b
  | limit v _ l a => exact Divisors.limit_mem fun ε z => ⟨_, a ε z, fun x => (l ε z _).trans (mul_le_mul_of_nonneg_left (f.twin_le x).1 z.le)⟩

abbrev source : T₀.counted.Hom T.counted.toSource := f.surface.source f.ground

variable {A₀ : T₀.counted.Atlas} {A : T.counted.Atlas}

def hom (m : ∀ k, f.source.Maps (A₀.piece k) (A.piece k)) : A₀.model.Hom A.model f.pull :=
  Counted.Atlas.hom m f.isPull (fun ψ => funext (f.val_exp · ψ)) ⟨1, one_pos, fun p => by
    obtain ⟨-, b⟩ | ⟨q, -, b, -, l⟩ := f.pull_cases p <;> rw [b, one_mul]; exacts [(weak_pos p).le, l]⟩

def homSeen (m : ∀ k, f.source.Maps (A₀.piece k) (A.piece k)) (dense : AreDense (Seen.val (T := T)) weak) : A₀.model.Hom (A.model.restrict dense) (· ∘ f.below) :=
  (f.hom m).restrict dense f.pull_seen

abbrev square (h₀ : T₀.HasSquare) (h : T.HasSquare) : h₀.counted.Hom h.counted.toSource := f.surface.power f.ground h₀.full h.full (by have := T.rank; omega)

theorem square_change (h₀ : T₀.HasSquare) (h : T.HasSquare) (i) : (f.square h₀ h).change.hom.comp (h₀.hom i).change.hom = (h.hom i).change.hom.comp f.source.change.hom :=
  Source.Hom.change_comm _ _ _ _ (f.surface.power_emb f.ground h₀.full h.full _ i) (f.surface.expPower_expo_eq_expo_exp i)

variable {h₀ : T₀.HasSquare} {h : T.HasSquare} {B₀ : h₀.counted.Atlas} {B : h.counted.Atlas}

theorem val_twin (x : T.SeenTwin) (ψ) : HasSquare.val T x.1 (f.surface.expPower 𝓖 𝓗 1 ψ) = HasSquare.val T₀ (f.twin x) ψ := by
  rw [← Finset.univ_sum_single ψ]; simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i, b, rfl⟩ := j.exists_eq
  rw [← Square.copyExponentMap_single, f.surface.expPower_expo_eq_expo_exp, HasSquare.val_expo_eq_val_proj, HasSquare.val_expo_eq_val_proj, val_exp]
  exact f.pull_seen _ (x.at' i)

def homTwin (k₀ : h₀.Above A₀ B₀) (k : h.Above A B) (m : ∀ j, (f.square h₀ h).Maps (B₀.piece j) (B.piece j)) (dense : AreDense (SeenTwin.val (T := T)) Twin.weak) :
    k₀.model.Hom (k.model.restrict dense) (· ∘ f.twin) :=
  ⟨⟨fun x => .inl ⟨f.twin x, fun _ => rfl⟩, (f.pulls_twin ·)⟩, (f.square h₀ h).change, fun j => (m j).exp, fun j => (m j).chart, fun _ φ => funext (f.val_twin · φ.1),
    1, one_pos, fun x => (f.twin_le x).2.trans (one_mul _).ge⟩

def _root_.FormsAsCovers.Summit.Total.HasSquare.Above.homSeen (k : h.Above A B) (a : AreDense (Seen.val (T := T)) weak) (b : AreDense (SeenTwin.val (T := T)) Twin.weak)
    (i : Fin 2) : (A.model.restrict a).Hom (k.model.restrict b) (· ∘ SeenTwin.at' i) :=
  Model.Hom.corestrict ((k.over.hom i).restrict b (ρ := Seen.val ∘ SeenTwin.at' i) fun _ _ => rfl) a

theorem exists_atlases (A₀ : T₀.counted.Atlas) (B₀ : h₀.counted.Atlas) (h : T.HasSquare) : ∀ᶠ A in T.counted.aligned, (∀ k, f.source.Maps (A₀.piece k) (A.piece k)) ∧
    ∀ᶠ B in h.counted.aligned, h.Above A B ∧ ∀ j, (f.square h₀ h).Maps (B₀.piece j) (B.piece j) :=
  (A₀.eventually_maps _).mono fun A m => ⟨m, (h.eventually_above A).and (B₀.eventually_maps _)⟩

include f in
theorem hasSquare (h : T₀.HasSquare) : T.HasSquare := Total.hasSquare ⟨f.ground ▸ h.full.1, h.full.2, h.full.3⟩

end Total.Hom

namespace LieCover
open GaussianFoundations GaussianFoundations.Integers FormsAsCovers.Powers FormsAsCovers.Close
variable {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : Ideles.DegOne (Fld n) → flow Λ}

structure _root_.FormsAsCovers.Summit.Total.IsTarget (T : Total 𝓖 𝓗 S) : Prop where
  reweighted : T.HasExplicitMajorants
  persists : T.Persists
  square : T.HasSquare
  finiteDim : ∃ (Y : _) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ S.F = .of N

variable (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr)
include abs true frob

theorem exists_target (𝓗 : Grand.Setting L (Graph.base n)) (rank : 2 ≤ frank n) (B : Total.Bases n) {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (left : 𝓖.SeesLegs)
    (right : 𝓗.SeesLegs) {G : Total.Ground L n} (full : G.IsFull) (C : ℕ → LieCover Λ) (bad : ℕ → Finset (Ideles.Place (Fld n)))
    (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) : ∃ (X : _) (T : Total 𝓖 𝓗 X), T.ground = G ∧ T.bases = B ∧ T.IsTarget ∧ ∀ j, (C j).IsUnder Fr (bad j) T := by
  obtain ⟨X, T₀, dim, rfl, rfl, square, persists, under⟩ := exists_tower 𝓗 abs true frob rank B uses left right full C bad finite
  obtain ⟨T, core, bases, base, reweighted⟩ := T₀.exists_reweighted
  exact ⟨X, T, congrArg _ core, bases, ⟨reweighted, by rwa [Total.Persists, base], Total.hasSquare (core ▸ square.full), dim⟩, by simpa only [IsUnder, base] using under⟩

theorem exists_finer (h : T₀.IsTarget) (C : LieCover Λ) (bad : Finset (Ideles.Place (Fld n))) :
    ∃ (X : _) (T : Total 𝓖 𝓗 X) (_ : T₀.Hom T), T.bases = T₀.bases ∧ T.IsTarget ∧ C.IsUnder Fr bad T := by
  obtain ⟨⟨_, N, dim, old⟩, X, new, good⟩ := And.intro h.finiteDim (C.exists_surface 𝓗 bad abs true frob T₀.rank)
  obtain ⟨⟨Y, K, dim, a, b⟩, l, _, follows, lim⟩ := And.intro (FormsAsCovers.Cover.exists_finiteDim_sup abs N dim C.cover C.lie) (FormsAsCovers.Cover.Hartogs.exists_universal 𝓗 X)
  obtain ⟨G, good, full, bounded⟩ := good follows
  obtain ⟨S, f, e, onto⟩ := Total.Surface.exists_join (Nat.rec S₀ fun _ _ => X) (CoverField.moderate_of_finiteDim K dim).some <| by
    rintro (_ | _); exacts [(congrArg _ old).trans_le a, (congrArg _ new).trans_le b]
  obtain ⟨D, same⟩ := Total.exists_core T₀.rank T₀.uses.choose_spec 𝓗 S T₀.ground
  obtain ⟨T, g, -, -, bases, base, reweighted⟩ := Total.exists_hom (G := {r | ∀ j, (r.1, r.2 ∘ (f (j + 1)).index) ∈ G}) h.reweighted h.persists (f 0) D same.symm
    (fun _ _ _ _ r => eventually_countable_forall.2 fun j => (lim (FormsAsCovers.Cover.Hartogs.follows_smaller D r (f (j + 1)))).eventually full) fun i => by
      obtain ⟨_ | j, k, rfl⟩ := onto i
      · exact let ⟨φ, l⟩ := T₀.bounded k; ⟨(f 0).wide φ, fun q m fin => (l ((f 0).place q) m.2 fin).trans_eq congr($((f 0).val_place q) φ)⟩
      · exact let ⟨φ, l⟩ := bounded k; ⟨(f (j + 1)).wide φ, fun q m fin => (l ((f (j + 1)).place q) (m.1 j) fin).trans_eq congr($((f (j + 1)).val_place q) φ)⟩
  refine ⟨S, T, g, bases, ⟨reweighted, fun _ k E _ _ _ _ r => ?_, g.hasSquare h.square, Y, K, dim, e⟩, good.comap (X := X) (f 1) fun _ m => (base.le m).1 0⟩
  rw [base]
  exact (eventually_countable_forall.2 fun j => (lim (FormsAsCovers.Cover.Hartogs.follows_smaller E r ((f (j + 1)).trans k))).eventually full).and (h.persists ((f 0).trans k) E r)

omit abs true frob [World L] [Arith L] in
theorem finer_nonvacuous {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) :
    ∃ (L : Lin) (_ : World L) (_ : Arith L) (Z : GaussianFoundations.Flow) (W : Integers.Cover (thetaCode L) Z) (Λ : LanglandsGroupTheory.Labels W (Fld n)) (Fr : _) (𝓖 : Grand.Setting L n) (𝓗 S₀ : _)
      (T₀ : Total 𝓖 𝓗 S₀), LanglandsGroupTheory.IsAbsolute W ∧ AreFrobenius Λ Fr ∧ T₀.IsTarget ∧
        ∀ (C : LieCover Λ) bad, ∃ (S : _) (T : Total 𝓖 𝓗 S) (_ : T₀.Hom T), T.bases = T₀.bases ∧ T.IsTarget ∧ C.IsUnder Fr bad T := by
  obtain ⟨L, _, _, Z, W, Λ, Fr, abs, true, frob, -⟩ := FormsAsCovers.Cover.exists_labels (n := n)
  obtain ⟨⟨𝓖, -, sees, uses⟩, 𝓗, legs⟩ := And.intro (Total.exists_setting (L := L) rank Classical.ofNonempty (S := ∅) (by simp)) (Powers.Points.exists_seesLegs_one L n)
  obtain ⟨_, _, M, lie, -⟩ := W.exists_lie (X := (⊤ : L.Sub Unit)) (GaussianFoundations.Class.top _) one_pos
  obtain ⟨⟨C, -⟩, G, full⟩ := And.intro (exists_above Λ abs M lie) (Total.Ground.exists_isFull L n)
  obtain ⟨S, T, -, -, h, -⟩ := exists_target abs true frob 𝓗 rank (Total.nonempty_bases hi two).some uses sees legs full (fun _ => C) (fun _ => ∅)
    fun _ => (Set.finite_singleton 1).subset (Set.image_subset_iff.2 fun _ => id)
  exact ⟨L, _, _, Z, W, Λ, Fr, 𝓖, 𝓗, S, T, abs, frob, h, exists_finer abs true frob h⟩

end LieCover
end FormsAsCovers.Summit
