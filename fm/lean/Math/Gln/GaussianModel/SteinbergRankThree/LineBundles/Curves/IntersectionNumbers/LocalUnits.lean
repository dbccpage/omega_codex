import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Cokernel

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {c : AddSubmonoid M.Λ} {P : NefGradedModule M R} {A B : P.Sub} {I : Set (M.S × M.Λ)} {μ : M.Λ}

theorem of_eq {s μ ν} (h : s ∈ M.sec μ) (e : μ = ν) : s ∈ M.sec ν := e ▸ h

theorem le_nef (k : c ∈ M.cones) : c ≤ M.nef := (M.cone_le k).trans (AddSubmonoid.closure_le.2 fun _ ⟨_, _, _, h⟩ => M.net_nef h)

theorem exists_cone (k : c ∈ M.cones) (m : μ ∈ c) : ∃ x : Cone c, μ = x := ⟨⟨⟨μ, le_nef k m⟩, m⟩, rfl⟩

theorem exists_sub (k : c ∈ M.cones) (m : μ ∈ AddSubgroup.closure (c : Set M.Λ)) : ∃ x y : Cone c, μ = x - y := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨x, rfl⟩ := exists_cone k m; exact ⟨x, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ p q => obtain ⟨x, y, rfl⟩ := p; obtain ⟨x', y', rfl⟩ := q; exact ⟨x + x', y + y', by push_cast; abel⟩
  | neg _ _ p => obtain ⟨x, y, rfl⟩ := p; exact ⟨y, x, by simp⟩

def Kills (c : AddSubmonoid M.Λ) (I : Set (M.S × M.Λ)) (A B : P.Sub) : Prop :=
  ∀ s ∈ I, s.2 ∈ AddSubgroup.closure (c : Set M.Λ) ∧ ∀ a b : M.nef, b - a = s.2 → ∀ x ∈ A.obj a, P.act a b s.1 x ∈ B.obj b

theorem Kills.thin (e : Kills c I A B) (h : B.IsFormula) (p : P.Good) (k : c ∈ M.cones) (g : M.Generates c I) :
    ∃ D, Thin D ∧ ∀ᶠ q in atTop, pull c (A.hilbert - B.hilbert) q ≤ D q := by
  obtain ⟨N, u, X, -, x, -, -, rfl, -⟩ := exists_images h p
  obtain ⟨i, μ, m, n, s, net, g⟩ := g
  obtain ⟨D, t, d⟩ := x.thin k net m
  have v {t} (h : t ∈ ⨆ p ∈ I, (M.sec (μ - p.2)).map (.mulLeft ℚ p.1)) : ∀ᶠ q : Multiset (Sys c) in atTop,
      t ∈ into P (A.obj (total Sys.deg q).1) ((X.comap u).obj ((total Sys.deg q).1 + ⟨μ, M.net_nef net⟩)) := by
    rw [iSup_subtype'] at h
    induction h using Submodule.iSup_induction' with
    | zero => simp
    | add _ _ _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
    | mem r _ h =>
      obtain ⟨t, h, rfl⟩ := h
      obtain ⟨x, y, z⟩ := exists_sub k (e _ r.2).1
      refine (eventually_ge_atTop {.full y}).mono fun _ l => ?_
      obtain ⟨q, rfl⟩ := exists_add_of_le l
      have w : (x + total Sys.deg q).1.1 - (total Sys.deg ({.full y} + q)).1.1 = r.1.2 := by simp [z]
      exact mul_mem_into (w ▸ i _ r.2) (of_eq h (by rw [← w]; push_cast; abel)) ((e _ r.2).2 _ _ w)
  refine ⟨_, t, (eventually_all.2 fun i => v (g i)).mono fun q v => ?_⟩
  simp only [pull_apply]; generalize (total Sys.deg q).1 = a at v
  have := short p; have := short x.1
  refine le_trans ?_ (d a ((A.obj a).map (u.app a)) ?_)
  · have := length_inf_ker_add_map ((X.obj a).mkQ ∘ₗ u.app a) (A.obj a)
    rw [Submodule.map_comp, length_map_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ] at this
    change rlen _ - rlen ((X.obj a).comap (u.app a)) ≤ _; linarith [realLength_mono (inf_le_right (a := A.obj a) (b := (X.obj a).comap (u.app a)))]
  · rintro i _ ⟨z, m, rfl⟩; rw [← u.comm (v i).1.1]; exact (v i).1.2 z m

theorem quartic_hilbert (h : A.IsFormula) (p : P.Good) (k : c ∈ M.cones) : A.hilbert ∈ quartic c :=
  hilbert_mem (fun x => mem_quartic.2 ⟨_, x.approx k⟩) h p

theorem Kills.form_eq_zero (e : Kills c I A B) (h : A.IsFormula) (h' : B.IsFormula) (p : P.Good) (k : c ∈ M.cones) (l : B ≤ A) {s}
    (m : μ ∈ AddSubgroup.closure (c : Set M.Λ)) (g : M.Generates c (insert (s, μ) I)) (o) : form c o (A.hilbert - B.hilbert) μ = 0 := by
  obtain ⟨x, y, rfl⟩ := exists_sub k m
  let u := P.times (g.1 _ (.inl rfl) : s ∈ M.sec (x.1 - y.1))
  have z {a b : M.nef} (e : b.1 - a = x.1 - y.1) : y.1 + b = x.1 + a := by ext; push_cast; grind
  obtain ⟨D, t, d⟩ := Kills.thin (A := A.shift y ⊓ (B.shift x).comap u) (Set.forall_mem_insert.2 ⟨⟨m, fun a b e v m => by
    change P.act _ (y.1 + b) s v ∈ B.obj (y.1 + b); rw [z e]; exact m.2⟩,
    fun s m => ⟨(e s m).1, fun a b w v n => (e s m).2 _ _ (by simpa) v n.1⟩⟩) (h'.shift y) (p.shift _) k g
  obtain ⟨D', t', d'⟩ := Kills.thin (A := A.shift x) (Set.forall_mem_insert.2 ⟨⟨m, fun a b e v m => Submodule.mem_sup_left (by
    change _ ∈ (A.obj (y.1 + b)).map (P.act (y.1 + b) _ s); rw [z e]; exact ⟨v, m, rfl⟩)⟩,
    fun s m => ⟨(e s m).1, fun a b w v n => Submodule.mem_sup_right ((e s m).2 _ _ (by simpa) v n)⟩⟩)
    (((h.shift y).map (p.shift _) (p.shift _) u).sup (h'.shift x) (p.shift _)) (p.shift _) k g
  obtain ⟨q, d⟩ := eventually_atTop.1 (d.and d')
  have w := sub_mem (quartic_hilbert h p k) (quartic_hilbert h' p k)
  obtain ⟨f, a⟩ := mem_quartic.1 w
  obtain ⟨E, F⟩ := ((t.add t').shift q).agree a.1 a.2 (x := {.full x} + q) (x' := {.full y} + q) fun r => by
    obtain ⟨d, d'⟩ := d (r + q) le_add_self
    grw [← d, ← d']; simp only [add_left_comm r]; generalize r + q = r
    simp only [pull_apply, map_add, total_singleton, Sys.full_deg, AddSubmonoid.coe_add]; generalize (total Sys.deg r).1 = b
    have := short p
    let v := P.act (y.1 + b) (x.1 + b) s
    have i : B.obj (y.1 + b) ≤ A.obj _ ⊓ (B.obj _).comap v := le_inf (l _) fun _ => B.act_mem (by simpa using g.1 _ (.inl rfl))
    have j : (A.obj _).map v ⊔ B.obj _ ≤ A.obj _ := sup_le (Submodule.map_le_iff_le_comap.2 fun _ => A.act_mem (by simpa using g.1 _ (.inl rfl))) (l _)
    have := length_inf_ker_add_map ((B.obj _).mkQ ∘ₗ v) (A.obj _)
    rw [Submodule.map_comp, length_map_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ] at this
    change |rlen _ - rlen _ - (rlen _ - rlen _)| ≤ rlen (A.obj _ ⊓ (B.obj _).comap v) - rlen (B.obj _) + (rlen (A.obj _) - rlen ((A.obj _).map v ⊔ B.obj _))
    rw [abs_le]; constructor <;> linarith [realLength_mono i, realLength_mono j]
  have n (b d : Multiset (Sys c)) : form c o (A.hilbert - B.hilbert) (x - y) (weight b) (weight d) = 0 := by
    rw [show (x - y : M.Λ) = weight ({.full x} + q) - weight ({.full y} + q) by simp [weight_eq], map_sub]
    simp only [a.eq.2, a.eq.1, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, extend_apply, a.third.eq, (a.fourth _).eq, E, F, sub_self]
  refine AddMonoidHom.ext fun ν => Curves.form_eq_zero w fun b => ?_
  rw [form_swap₂, Curves.form_eq_zero w fun d => by simpa only [weight_eq, total_singleton, Sys.full_deg] using n {.full b} {.full d}]; rfl

end SteinbergRankThree.Bundles.Curves.Forms
