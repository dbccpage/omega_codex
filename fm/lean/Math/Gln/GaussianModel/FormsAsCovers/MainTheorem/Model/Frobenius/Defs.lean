import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Product

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Line Filter Topology

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {r : ℚ}

theorem Line.isConvex_stretch {π : P' → P} (h : ∀ {A}, IsConvex A → IsConvex (A ∘ π)) (t : ℝ) {u : P × ℝ → ℝ} (c : IsConvex u) : IsConvex (u ∘ Prod.map π (t * ·)) :=
  .of_limit fun ε z => by
  obtain ⟨M, l⟩ := (h isConvex_majorant).exists_size
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt z (M + |t|)
  obtain ⟨ι, _, _, A, a, c, n⟩ := exists_net c δ p
  refine ⟨_, .sup' Finset.univ_nonempty fun i _ => (isConvex_fst (h (c i))).add ((isConvex_snd (a i * t)).congr fun x => mul_assoc (a i) t x.2),
    .symm fun x => (n.abs_le (π x.1, t * x.2)).trans ?_⟩
  have := majorant_pos x
  grw [← s, mul_right_comm, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left (by
    simp only [majorant_eq, abs_mul]; linarith! [l.le x.1, mul_nonneg (abs_nonneg t) (majorant_pos x.1).le, mul_nonneg l.nonneg (abs_nonneg x.2)]) p.le

theorem Model.Hom.exists_stretch {π : P' → P} (g : X.Hom X' (· ∘ π)) (ne : r ≠ 0) : letI R := rational X.k X.F ℚ; letI R' := rational X'.k X'.F ℚ
    ∃ e : X.line.Hom X'.line (· ∘ Prod.map π (r * ·)), (∀ a, e.change.j a = g.change.j a) ∧ (∀ q, e.change.hom (R.x q) = R'.x (r * q)) ∧
      ∀ s, e.change.hom (emb X.F R.G s) = emb X'.F R'.G (g.change.hom s) := by
  let R := rational X.k X.F ℚ; let R' := rational X'.k X'.F ℚ
  obtain ⟨c, const, new, old⟩ : ∃ c : Change X.k R.G X'.k R'.G, (∀ a, c.j a = g.change.j a) ∧ (∀ q, c.hom (R.x q) = R'.x (r * q)) ∧
      ∀ s, c.hom (emb X.F R.G s) = emb X'.F R'.G (g.change.hom s) := by
    obtain ⟨φ, old, new⟩ := R'.exists_hom (emb X'.F R'.G) (R'.x.compAddMonoidHom (.mulLeft r)) (fun _ _ => R'.fixed ..)
      fun _ _ _ inj => R'.independent ((mul_right_injective₀ ne).comp inj)
    exact ⟨(R.lift R' g.change).trans (.same φ fun a => R'.const a ▸ old _), DFunLike.congr_fun (R.lift_j R' g.change),
      fun q => (congrArg φ (R.lift_x R' g.change q)).trans (new q), fun s => (congrArg φ (R.lift_hom_emb R' g.change s)).trans (old _)⟩
  obtain ⟨C, z, l⟩ := g.weak
  refine ⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, isConvex_stretch g.isPull.convex r⟩, c, fun n => (g.exp n).prodMap (.mulLeft r), fun n => ?_, fun n φ => funext fun p => ?_,
    C + |(r : ℝ)|, by positivity, fun p => ?_⟩, const, new, old⟩
  · change (X.slow n).chart.Maps (X'.slow n).chart c.hom ((g.exp n).prodMap (.mulLeft r))
    exact ⟨fun φ => (map_mul c.hom ..).trans (congrArg₂ _ (new _) ((old _).trans (congrArg _ ((g.maps n).x φ.1)))),
      ((X'.slow n).tendsto_emb_image_sections.comp (g.maps n).base).congr fun _ => (Set.image_comm old).symm⟩
  · exact congrArg₂ (· + ·) (congrFun (g.val n φ.1) p.1) (show ((r * φ.2 : ℚ) : ℝ) * p.2 = φ.2 * (r * p.2) by push_cast; ring)
  simp only [Function.comp, Model.line_weak, Prod.map, abs_mul] at l ⊢
  nlinarith [l p.1, X'.weak_pos p.1, abs_nonneg p.2, abs_nonneg (r : ℝ)]

namespace Far.Line.Product
variable (f : Product ι X X') (r)

def stretch (p : P') : P' := f.pair (f.fst p) (r * f.υ · p)

@[simp] theorem fst_stretch (p) : f.fst (f.stretch r p) = f.fst p := f.fst_pair ..

@[simp] theorem υ_stretch (i p) : f.υ i (f.stretch r p) = r * f.υ i p := f.υ_pair ..

structure Frobenius where
  hom : X'.Hom X' (· ∘ f.stretch r)
  const (a) : hom.change.j a = a
  new (w) : hom.change.hom (f.x w) = f.x (r • w)
  old (s) : hom.change.hom (f.hom.change.hom s) = f.hom.change.hom s

class IsPerfect : Prop where
  nonempty {r : ℚ} : r ≠ 0 → Nonempty (f.Frobenius r)
  eta (p) : f.pair (f.fst p) (f.υ · p) = p
  ext {L : Type} [OpField L] {φ ψ : X'.F →ₒ L} : (∀ w, φ (f.x w) = ψ (f.x w)) → (∀ s, φ (f.hom.change.hom s) = ψ (f.hom.change.hom s)) → ∀ a, φ a = ψ a

variable {r}

def frobenius [f.IsPerfect] (ne : r ≠ 0) : f.Frobenius r := (IsPerfect.nonempty ne).some

theorem stretch_stretch (s p) : f.stretch r (f.stretch s p) = f.stretch (r * s) p := by simp [stretch, mul_assoc]

@[simp] theorem stretch_one [f.IsPerfect] (p) : f.stretch 1 p = p := by simpa [stretch] using IsPerfect.eta (f := f) p

theorem hom_ext {K F L : Type} [OpField K] [OpField F] [Consts K F] [Algebra ℚ K] [OpField L] (R : Rational K F ℚ) {φ ψ : R.G →ₒ L} (new : ∀ q, φ (R.x q) = ψ (R.x q))
    (old : ∀ s, φ (emb F R.G s) = ψ (emb F R.G s)) : ∀ a, φ a = ψ a :=
  R.induction new old (by simp +contextual) (by simp +contextual)
    (fun a e => left_inv_eq_right_inv (a := φ a) (by rw [← map_mul, a.inv_mul, map_one]) (by rw [e, ← map_mul, a.mul_inv, map_one]))
    (isClosed_eq (AddMonoidHomClass.isometry_of_norm φ φ.rank_map).continuous (AddMonoidHomClass.isometry_of_norm ψ ψ.rank_map).continuous)

instance : (refl X).IsPerfect := ⟨fun _ => ⟨.refl X, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => id⟩

instance [h : f.IsPerfect] : f.line.IsPerfect := by
  let R := rational X'.k X'.F ℚ
  refine ⟨fun {r} ne => ?_, fun p => Prod.ext (h.eta p.1) rfl, fun {L _ φ ψ} new old => hom_ext R (fun q => ?_) (h.ext (φ := φ.comp (emb X'.F R.G)) (ψ := ψ.comp (emb X'.F R.G)) (fun w => ?_) old)⟩
  · obtain ⟨F⟩ := h.nonempty ne
    obtain ⟨e, const, new, old⟩ := F.hom.exists_stretch ne
    exact ⟨e, fun a => (const a).trans (F.const a), fun w => (map_mul e.change.hom ..).trans (congrArg₂ _ (new _) ((old _).trans (congrArg _ (F.new _)))),
      fun s => (old _).trans (congrArg _ (F.old s))⟩
  · rw [show R.x q = R.x q * emb X'.F R.G (f.x 0) by simp]; exact new (·.elim q 0)
  change φ (emb X'.F R.G _) = ψ (emb X'.F R.G _)
  rw [show emb X'.F R.G (f.x w) = R.x 0 * emb X'.F R.G (f.x w) by simp]; exact new (·.elim 0 w)

instance [h : f.IsPerfect] : f.spare.IsPerfect := by
  let R := rational X'.k X'.F ℚ; let T := rational X.k X.F ℚ
  refine ⟨fun {r} ne => ?_, fun p => Prod.ext (h.eta p.1) rfl, fun {L _ φ ψ} new old => hom_ext R (fun q => T.lift_x R f.hom.change q ▸ old (T.x q))
    (h.ext (φ := φ.comp (emb X'.F R.G)) (ψ := ψ.comp (emb X'.F R.G)) new fun s =>
      show φ (emb X'.F R.G _) = ψ (emb X'.F R.G _) from T.lift_hom_emb R f.hom.change s ▸ old (emb X.F T.G s))⟩
  obtain ⟨F⟩ := h.nonempty ne
  exact ⟨F.hom.line, fun a => (DFunLike.congr_fun (R.lift_j R F.hom.change) a).trans (F.const a), fun w => (R.lift_hom_emb R F.hom.change _).trans (congrArg _ (F.new w)),
    hom_ext T (φ := (R.lift R F.hom.change).hom.comp (T.lift R f.hom.change).hom) (ψ := (T.lift R f.hom.change).hom) (by simp) (by simp [F.old])⟩

theorem Frobenius.cancel {f : Product ι X X'} [h : f.IsPerfect] {s} (F : f.Frobenius r) (G : f.Frobenius s) (e : r * s = 1) : ∀ a, F.hom.change.hom (G.hom.change.hom a) = a :=
  h.ext (φ := F.hom.change.hom.comp G.hom.change.hom) (ψ := .id _) (by simp [F.new, G.new, smul_smul, e]) (by simp [F.old, G.old])

end Far.Line.Product
end FormsAsCovers.Summit
