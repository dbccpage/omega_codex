import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.RowPresentation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.FinitePointDetermination

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open scoped ENNReal NNReal
variable {R Λ ι κ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {δ δ' : ℝ≥0∞}

section
variable {V : Type} [AddCommGroup V] [Module Λ V] [Fintype ι] [Fintype κ]

def rowOf (f : ι → Module.End Λ V) : (ι → V) →ₗ[Λ] V := ∑ i, f i ∘ₗ .proj i

@[simp] theorem rowOf_apply (f : ι → Module.End Λ V) (ξ) : rowOf f ξ = ∑ i, f i (ξ i) := LinearMap.sum_apply ..

theorem rowOf_mem {f : ι → Module.End Λ V} {A B : Submodule Λ V} {ξ} (h : ∀ i, A ≤ B.comap (f i)) (m : ξ ∈ pi .univ fun _ : ι => A) : rowOf f ξ ∈ B :=
  rowOf_apply f ξ ▸ sum_mem fun i _ => h i (m i trivial)

theorem knot_le {X Rel L B A : Submodule Λ V} {z : Module.End Λ V} {α β : ι → Module.End Λ V} {E : κ → ι → Module.End Λ V} (sub : A ≤ Rel ⊓ X) (br : B ≤ Rel) (bl : B ≤ L)
    (hz : B ≤ B.comap z) (hα : ∀ i, Rel ⊓ X ≤ (Rel ⊓ X).comap (α i) ∧ L ≤ L.comap (α i)) (hβ : ∀ i, Rel ⊓ X ≤ Rel.comap (β i))
    (hE : ∀ k i, X ≤ X.comap (E k i) ∧ L ≤ L.comap (E k i) ∧ G ((Rel ⊓ X).map (E k i)) Rel ≤ δ) (total : G X (Rel ⊓ X ⊔ L) ≤ δ) (single : G (Rel ⊓ X ⊓ L) B ≤ δ) :
    let Ker := (pi .univ fun _ => X) ⊓ (pi .univ fun _ => B).comap (.pi fun k => rowOf (E k))
    G (A.map z) Rel ≤ G A (Ker.map (rowOf α) ⊔ B) + G (Ker.map (z ∘ₗ rowOf α - rowOf β)) B + ((Fintype.card ι + 1) * (Fintype.card κ + 1) : ℕ) * δ := by
  intro Ker
  let Z := (pi .univ fun _ => Rel ⊓ X) ⊓ (pi .univ fun _ => B).comap (.pi fun k => rowOf (E k))
  have le : (pi .univ fun _ : ι => Rel ⊓ X) ≤ pi .univ fun _ => X := pi_mono fun _ _ => inf_le_right
  have key : G Ker (Z ⊔ pi .univ fun _ => L) ≤ ∑ _ : ι, δ + (∑ _ : κ, ∑ _ : ι, δ + ∑ _ : κ, δ) := by
    refine (G.mono_left (inf_le_inf_left _ (comap_mono (pi_mono fun _ _ => bl)))).trans ((kernel_le G (.pi fun k => rowOf (E k)) (L := pi .univ fun _ => L) (L' := pi .univ fun _ => L)
      (X' := pi .univ fun _ => X) (A' := pi .univ fun _ => Rel) le
      (fun _ m k _ => rowOf_mem (hE k · |>.1) m) fun _ m k _ => rowOf_mem (hE k · |>.2.1) m).trans (add_le_add ?_ (add_le_add ?_ ?_)))
    · refine (G.anti_right fun ξ m => ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun _ _ => total))
      choose a i b j e using fun i => mem_sup.1 (m i trivial)
      exact mem_sup.2 ⟨a, fun _ _ => i _, b, fun _ _ => j _, funext e⟩
    · refine (G.mono_left ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun k _ => (G.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => (hE k i).2.2)))
      exact map_le_iff_le_comap.2 fun _ m k _ => rowOf_mem (fun i => map_le_iff_le_comap.1 (le_iSup (fun i => (Rel ⊓ X).map (E k i)) i)) m
    refine (G.mono_left fun ξ m => ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun _ _ => single))
    exact fun k u => ⟨⟨m.1.1 k u, m.1.2 k u⟩, m.2 k u⟩
  have a : G A (Z.map (rowOf α) ⊔ L) ≤ G A (Ker.map (rowOf α) ⊔ B) + G Ker (Z ⊔ pi .univ fun _ => L) :=
    (G.triangle ..).trans (add_le_add le_rfl ((le_of_sup G (sup_le_sup_left (le_sup_of_le_right bl) _)).trans ((G.anti_right
      ((Submodule.map_sup ..).trans_le (sup_le_sup_left (map_le_iff_le_comap.2 fun _ => rowOf_mem (hα · |>.2)) _))).trans (G.map_le ..))))
  have b : G (A ⊓ (Z.map (rowOf α) ⊔ L)) (Z.map (rowOf α) ⊔ B) ≤ δ := (le_of_sup G fun ξ m => by
    obtain ⟨_, ⟨u, i, rfl⟩, v, j, rfl⟩ := mem_sup.1 m.2
    exact add_mem (mem_sup_right (mem_sup_left ⟨u, i, rfl⟩))
      (mem_sup_left ⟨(Submodule.add_mem_iff_right _ (rowOf_mem (hα · |>.1) i.1)).1 (sub m.1), j⟩)).trans ((G.anti_right le_sup_right).trans single)
  have c : G (Z.map (rowOf α) ⊔ B) (Rel.comap z) ≤ G (Ker.map (z ∘ₗ rowOf α - rowOf β)) B := by
    refine (le_of_sup G (sup_le_sup_left (hz.trans (comap_mono br)) _)).trans ?_
    rw [G.map_left, G.map_left]
    exact le_of_inf G (inf_le_inf_right _ le) fun ξ m k => (Rel.sub_mem_iff_left (rowOf_mem hβ m.1)).1 (br k)
  grw [G.map_left, G.triangle _ (Z.map (rowOf α) ⊔ B), through G A (Z.map (rowOf α) ⊔ L), a, b, c, key]
  exact le_of_eq (by simp; ring)

end

variable {U : SubquotientModule₂ ℚ R Λ} {𝓡 : Graded ℚ R} {L Rel : ℚ → Submodule Λ U.V} {a b c T : ℚ} {s s' : R}

variable (G U Rel) in
abbrev defect (a b : ℚ) (s : R) : ℝ≥0∞ := G ((Rel a ⊓ U.part a).map (U.act a b s)) (Rel b)

theorem defect_mul (h : U.Over 𝓡) (m : s ∈ 𝓡.sec (c - b)) (m' : s' ∈ 𝓡.sec (b - a)) : defect G U Rel a c (s * s') ≤ defect G U Rel a b s' + defect G U Rel b c s := by
  rw [defect, h.mul m m', Module.End.mul_eq_comp, map_comp, G.map_left, defect, defect, G.map_left (U.act b c s)]
  refine (through G _ (Rel b) _).trans (add_le_add le_rfl (G.mono_left ?_))
  rintro _ ⟨⟨ξ, x, rfl⟩, r⟩; exact ⟨r, h.mem_part m' (h.part_le x.2)⟩

theorem defect_sum [Fintype ι] (h : U.Over 𝓡) {s : ι → R} (m : ∀ i, s i ∈ 𝓡.sec (b - a)) : defect G U Rel a b (∑ i, s i) ≤ ∑ i, defect G U Rel a b (s i) := by
  refine (G.mono_left ?_).trans (G.iSup_le_sum ..)
  rintro _ ⟨ξ, x, rfl⟩
  rw [h.map_sum _ m, LinearMap.sum_apply]; exact sum_mem fun i _ => mem_iSup_of_mem i ⟨ξ, x, rfl⟩

theorem _root_.FormsAsCovers.Blur.ModuleRanks.SubquotientModule₂.Alike.exists_rel {N N' : SubquotientModule₂ ℚ R Λ} {F 𝒞} {Z : Set Site} (h : N.Alike N' G F δ) (n : N.Over 𝓡) (n' : N'.Over 𝓡) (const : 𝓡.HasConsts)
    (cF : F.Countable) (c𝒞 : Set.Countable 𝒞) (on : ∀ p ∈ F, p ∈ 𝓡.letters ∧ Lies Z p.val) (off : ∀ c ∈ 𝒞, c ∈ consts R ∧ Lies Zᶜ c) :
    ∃ Rel, (N.prod N').bot ≤ Rel ∧ (∀ t, ∀ c ∈ 𝒞, (Rel t ⊓ (N.prod N').part t).map ((N.prod N').act t t c) ≤ Rel t) ∧
      ∀ p ∈ F, ∀ i, Holds G (N.prod N') (N.axis N' · i) Rel δ p.src p.tgt p.val := by
  have := cF.to_subtype; have := c𝒞.to_subtype
  obtain ⟨Rel, T, cT, bot, stable, k⟩ := h
  have l₁ : Lies Z fun p : F => p.1.val := lies_pi.2 fun p => (on p p.2).2
  have l₂ : Lies Zᶜ fun c : 𝒞 => c.1 := lies_pi.2 fun c => (off c c.2).2
  obtain ⟨S, -, cS, l⟩ := l₁.exists_countable
  obtain ⟨g₀, -, new⟩ := (Lies.of_fixed (x := (0 : R)) smul_zero).exists_copy (cS.union cT) l₂
  obtain ⟨g, e₁, e₂⟩ := Apart.exists_glue (g := 1) (h := g₀) ⟨Z, l₁, l₂⟩ ⟨S, by rwa [one_smul], new.mono (by simp)⟩
  obtain ⟨θ, e⟩ := exists_exchange g.toEmbedding ((cF.image Letter.val).union c𝒞)
  simp only [fun s : R => move_eq (g := g) g.toEmbedding (Nominal.lies s) fun _ _ => rfl] at e
  have axis := n.isAxis n'
  have u := n.prod n'
  let U := N.prod N'
  have mθ := const.mem θ.1.2; have mθ' := const.mem θ⁻¹.1.2
  have inv {t ξ} (m : ξ ∈ U.part t) (θ : (consts R)ˣ) : U.act t t θ⁻¹.1 (U.act t t θ.1 ξ) = ξ := by
    rw [u.act_act (const.mem θ⁻¹.1.2 t) (const.mem θ.1.2 t), ← Subring.coe_mul, θ.inv_mul]; exact u.eq_of_part m
  have part {t ξ} (m : ξ ∈ U.part t) (θ : (consts R)ˣ) : U.act t t θ.1 ξ ∈ U.part t := u.mem_part (const.mem θ.1.2 t) (u.part_le m)
  refine ⟨fun t => (Rel t).comap (U.act t t θ.1), fun t _ m => bot t (u.bot (mθ t) _ m), fun t c m => map_le_iff_le_comap.2 fun ξ x => ?_, fun p m i => ⟨?_, ?_, ?_⟩⟩
  · refine stable t _ (CField.smul_const g (off c m).1) (((e₂ ▸ new).apply ⟨c, m⟩).mono (by simp)) ⟨_, ⟨x.1, part x.2 θ⟩, ?_⟩
    rw [u.act_act (const.mem (CField.smul_const g (off c m).1) t) (mθ t), ← e c (.inr m), u.act_act (mθ t) (const.mem (off c m).1 t)]
  · rw [← G.map_left]; refine le_trans (G.mono_left ?_) (k p m).1
    rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
    refine ⟨_, ⟨x.1, part x.2 θ⟩, ?_⟩
    rw [u.act_act (on p m).1 (mθ _), u.act_act (mθ _) (on p m).1, e _ (.inl ⟨p, m, rfl⟩), show g • p.val = p.val from (congrFun e₁ ⟨p, m⟩).trans (one_smul ..)]
  · refine le_trans ?_ ((G.map_left (U.act p.src p.src θ.1) (U.part p.src) _).ge.trans (le_trans (G.mono_left (by exact map_le_iff_le_comap.2 fun _ m => part m θ)) ((k p m).2 i).1))
    refine le_of_inf G le_rfl fun ξ x y => ?_
    obtain ⟨r, a, v, b, e⟩ := mem_sup.1 y
    rw [← inv x θ, ← e, map_add]
    exact add_mem_sup ⟨mem_comap.2 ((inv a.2 θ⁻¹).symm.subst (motive := (· ∈ Rel _)) a.1), part a.2 _⟩ ((axis i).stable (mθ' _) _ b)
  refine le_trans ?_ ((G.map_left (U.act p.tgt p.tgt θ.1) ((Rel p.tgt).comap (U.act p.tgt p.tgt θ.1) ⊓ U.part p.tgt ⊓ N.axis N' p.tgt i) _).ge.trans
    ((G.mono_left (map_le_iff_le_comap.2 fun _ x => ?_)).trans ((k p m).2 i).2))
  exacts [le_of_inf G le_rfl fun ξ x y => inv x.1.2 θ ▸ u.bot (mθ' _) _ y, ⟨⟨x.1.1, part x.1.2 θ⟩, (axis i).stable (mθ _) _ x.2⟩]

namespace PointValueData
variable {D w : ℚ} {η : ℝ} (d : PointValueData s D w η)

def needs : Set (ℚ × R) := (⋃ i, {(w, d.α i), (D + w, d.β i), (D + w, d.err i)}) ∪ .range fun k => (D + w, d.u k)

theorem countable_needs : d.needs.Countable := (Set.countable_iUnion fun _ => Set.to_countable _).union (Set.countable_range _)

theorem needs_subset : d.needs ⊆ (sections R).all := Set.union_subset (Set.iUnion_subset fun i => by
  rintro _ (rfl | rfl | rfl); exacts [(d.mem i).1, (d.mem i).2.1, (d.mem i).2.2.1]) (Set.range_subset_iff.2 fun k => (d.mem' k).2.1)

def fresh (π : ℚ → ℚ → R → consts R) : Set R := ⋃ i, (⋃ (a) (b), {(π a b (d.α i)).1, (π a b (d.β i)).1}) ∪ ⋃ k, {ev (d.a k i), ev (d.b k i)}

theorem countable_fresh (π) : (d.fresh π).Countable := by simp [fresh]

def cost : ℕ := (Fintype.card d.ι + 1) * (Fintype.card d.κ + 1)

variable {K : Type} [OpField K] {n : ℕ} [NeZero n] {X : Polarised K Unit n} {s : X.Lim} (d : PointValueData s D w η)

theorem errors (t : ℚ) : X.geometry.G (X.geometry.Γ (t - D : ℚ)) (X.geometry.im (∑ i, d.α i * d.x i) (t - (D + w) : ℚ)) +
    X.geometry.G (⨆ i, X.geometry.im (d.err i) (t - (D + w) : ℚ)) ⊥ ≤
      .ofReal (X.tower.len (fun _ => (t - D : ℚ)) - (1 - η) * X.tower.len (fun _ => (t - (D + w) : ℚ)) + η * X.tower.len fun _ => t) := by
  let Y := X.geometry
  have m : ∑ i, d.α i * d.x i ∈ sec X.Lim w := sum_mem fun i _ => mul_const_mem (d.mem i).1 (d.mem i).2.2.2
  have a : Y.im (∑ i, d.α i * d.x i) (t - (D + w) : ℚ) ≤ Y.Γ (t - D : ℚ) := (Y.im_le m _).trans_eq (congrArg _ (by push_cast; ring))
  have b : ⨆ i, Y.im (d.err i) (t - (D + w) : ℚ) ≤ Y.Γ t := iSup_le fun i => (Y.im_le (d.mem i).2.2.1 _).trans_eq (congrArg _ (by push_cast; ring))
  obtain ⟨y, ny, dvd⟩ := d.small
  have l₁ := Y.len_le_rank b (iSup_le fun i => Y.im_le_of_dvd (dvd i))
  have l₂ := Y.le_len_im m (t - (D + w) : ℚ)
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.2 ⟨Y.ne_top le_rfl, Y.ne_top b⟩)] <;> [skip; refine (ENNReal.toReal_nonneg (a := Y.G (Y.Γ (t - D : ℚ))
    (Y.im (∑ i, d.α i * d.x i) (t - (D + w) : ℚ)) + Y.G (⨆ i, Y.im (d.err i) (t - (D + w) : ℚ)) ⊥)).trans ?_] <;>
  · rw [ENNReal.toReal_add (Y.ne_top le_rfl) (Y.ne_top b), Y.len_quot a]
    rw [X.len_eq] at l₁ l₂ ⊢
    exact add_le_add (sub_le_sub le_rfl ((mul_le_mul_of_nonneg_right d.large (X.tower.len_nonneg _)).trans l₂)) (l₁.trans (mul_le_mul_of_nonneg_right ny (X.tower.len_nonneg _)))

theorem defect_le {U : SubquotientModule₂ ℚ X.Lim Λ} {𝓡 𝓡' L Rel ν τ π t} (m : IsModel X ν τ 𝓡' π) (const' : 𝓡'.HasConsts) (ms : s ∈ 𝓡'.sec D) (needs : d.needs ⊆ 𝓡'.all) (le : t ≤ τ)
    (x : IsAxis U 𝓡 L) (const : 𝓡.HasConsts) (fin : U.len G T ≠ ∞) (bot : U.bot ≤ Rel) (one : Holds G U L Rel δ T T 1) (letters : ∀ k, defect G U Rel T T (ev (d.s₀ k)) ≤ δ)
    (exact₁ : ∀ a, (Rel T ⊓ U.part T).map (U.act T T (π a a 1)) ≤ Rel T)
    (exact : ∀ c ∈ d.fresh π, c ∈ consts X.Lim → Lies (even '' zone)ᶜ c → (Rel T ⊓ U.part T).map (U.act T T c) ≤ Rel T) :
    defect G U Rel T T (π (t - D) t s).1 ≤ .ofReal (ν / X.tower.v) * U.len G T *
      .ofReal (X.tower.len (fun _ => (t - D : ℚ)) - (1 - η) * X.tower.len (fun _ => (t - (D + w) : ℚ)) + η * X.tower.len fun _ => t) + d.cost * δ := by
  have u := x.laws
  refine le_trans ?_ (add_le_add (mul_le_mul_right (d.errors t) _) le_rfl)
  replace ms := Graded.mem_sub (p := (D, s)) ms t
  have mα (i) : d.α i ∈ 𝓡'.sec (t - D - (t - (D + w))) := by
    rw [show t - D - (t - (D + w)) = w by ring]; exact needs (a := (w, _)) (.inl (Set.mem_iUnion_of_mem i (.inl rfl)))
  have mβ (i) := Graded.mem_sub (needs (.inl (Set.mem_iUnion_of_mem i (.inr (.inl rfl))))) t
  have me (i) := Graded.mem_sub (needs (.inl (Set.mem_iUnion_of_mem i (.inr (.inr rfl))))) t
  have mu (k) := Graded.mem_sub (needs (.inr ⟨k, rfl⟩)) t
  dsimp only at ms mβ me mu
  obtain lt | le' := lt_or_ge τ (t - D)
  · rw [m.zero ms (.inl lt), defect, Subring.coe_zero, u.zero]; simp
  generalize t - D = a, t - (D + w) = a₀ at *
  let ρ : consts X.Lim →ₙ+* Module.End Λ U.V := ⟨⟨fun c => U.act T T c, fun a b => u.mul (const.mem a.2 T) (const.mem b.2 T)⟩, u.zero .., fun a b => u.add (const.mem a.2 T) (const.mem b.2 T)⟩
  let e : consts X.Lim →+* consts X.Lim := ev.restrict _ _ fun _ => move_const even
  let E k i : consts X.Lim := ⟨_, (d.mem' k).1⟩ * ⟨_, ((d.mem' k).2.2 i).1⟩ - ⟨_, ((d.mem' k).2.2 i).2⟩
  let z i : consts X.Lim := ⟨_, (d.mem i).2.2.2⟩
  have sum {ι : Type} [Fintype ι] {f : ι → X.Lim} {b} (mf : ∀ i, f i ∈ 𝓡'.sec (b - a₀)) (c : ι → consts X.Lim) :
      ∑ i, f i * c i ∈ 𝓡'.sec (b - a₀) ∧ π a₀ b (∑ i, f i * c i) = ∑ i, π a₀ b (f i) * e (c i) := by
    have mem (i) := Graded.mul_mem' (mf i) (const'.mem (c i).2 a₀)
    refine ⟨sum_mem fun i _ => mem i, (m.isRep.map_sum _ mem).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    obtain ⟨p, -, h⟩ := m.one_eq a₀
    rw [m.isRep.mul (mf i) (const'.mem (c i).2 a₀), show π a₀ a₀ (c i) = π a₀ a₀ 1 * e (c i) from
      Subtype.ext ((m.const (c i).2 (const' _ (c i).2) _).trans (by rw [Subring.coe_mul, h]; exact commute_evenEmbedding_oddEmbedding ..)), ← mul_assoc, m.isRep.mul_one (mf i)]
  have part (c) : U.part T ≤ (U.part T).comap (ρ c) := fun _ h => u.mem_part (const.mem c.2 T) (u.part_le h)
  have axis (c) : L T ≤ (L T).comap (ρ c) := x.stable (const.mem c.2 T)
  have off {c : X.Lim} (h : Lies zoneᶜ c) : Lies (even '' zone)ᶜ (ev c) := (lies_move _ h).mono (Set.image_compl_subset even.injective)
  have fα (i) := exact _ (Set.mem_iUnion_of_mem i (.inl (Set.mem_iUnion₂.2 ⟨a₀, a, .inl rfl⟩))) (π ..).2 (m.off (mα i) (d.outside i).1)
  have fβ (i) := exact _ (Set.mem_iUnion_of_mem i (.inl (Set.mem_iUnion₂.2 ⟨a₀, t, .inr rfl⟩))) (π ..).2 (m.off (mβ i) (d.outside i).2.1)
  have fa (k i) := exact _ (Set.mem_iUnion_of_mem i (.inr (Set.mem_iUnion_of_mem k (.inl rfl)))) (move_const _ ((d.mem' k).2.2 i).1) (off ((d.outside i).2.2 k).1)
  have fb (k i) := exact _ (Set.mem_iUnion_of_mem i (.inr (Set.mem_iUnion_of_mem k (.inr rfl)))) (move_const _ ((d.mem' k).2.2 i).2) (off ((d.outside i).2.2 k).2)
  have f₁ := exact₁ a
  have key := knot_le (G := G) (δ := δ) (A := (Rel T ⊓ U.part T).map (ρ (π a a 1))) (z := ρ (π a t s)) (α := fun i => ρ (π a₀ a (d.α i))) (β := fun i => ρ (π a₀ t (d.β i)))
    (E := fun k i => ρ (e (E k i))) (le_inf f₁ (map_le_iff_le_comap.2 (inf_le_right.trans (part _)))) (bot T) (x.bot T) (u.bot (const.mem (π ..).2 T))
    (fun i => ⟨fun _ h => ⟨fα i ⟨_, h, rfl⟩, part _ h.2⟩, axis _⟩) (fun i => map_le_iff_le_comap.1 (fβ i)) (fun k i => ⟨part _, axis _, by
      refine (le_of_sup G ?_).trans ((defect_mul (Rel := Rel) u (const.mem (move_const even (d.mem' k).1) T) (const.mem (move_const even ((d.mem' k).2.2 i).1) T)).trans
        ((add_le_add (G.eq_zero (fa k i)).le (letters k)).trans_eq (zero_add _)))
      rintro _ ⟨ξ, h, rfl⟩
      rw [map_sub, map_sub, map_mul]; exact sub_mem (mem_sup_left ⟨ξ, h, rfl⟩) (mem_sup_right (fb k i ⟨ξ, h, rfl⟩))⟩) one.total one.single
  rw [← map_comp, ← Module.End.mul_eq_comp, ← map_mul, m.isRep.mul_one ms] at key
  rw [mul_add]
  refine key.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · have := m.below (G := G) u const fin le' (f := fun _ : Unit => 1) (fun _ => 𝓡'.one_mem' a) fun _ : Unit => (sum mα z).1
    simp only [iSup_const, Space.im, Space.times_one] at this
    refine le_trans (G.mono (map_mono (inf_le_right.trans u.part_le)) (sup_le_sup_right ?_ _)) this
    rintro _ ⟨ξ, h, rfl⟩
    refine ⟨fun i => ρ (e (z i)) ξ, ⟨fun i _ => u.mem_part (const.mem (e _).2 T) h, fun k _ => ?_⟩, ?_⟩
    · have := congr(ρ (e $(show ∑ i, E k i * z i = 0 from Subtype.ext (by simpa [E, z] using d.zero k))) ξ)
      simp only [map_sum, map_mul, map_zero, LinearMap.sum_apply] at this
      exact Set.mem_of_eq_of_mem ((rowOf_apply ..).trans this) (zero_mem _)
    change _ = ρ _ ξ
    rw [(sum mα z).2]; simp
  have := m.below (G := G) (b := t) u const fin le (g := Empty.elim) me Empty.rec
  simp only [iSup_of_empty, bot_sup_eq] at this
  refine le_trans (le_of_sup G ?_) this
  rintro _ ⟨ξ, h, rfl⟩
  have eq (i) : π a t s * π a₀ a (d.α i) - π a₀ t (d.β i) = π a₀ t (d.err i) + ∑ k, π a₀ t (d.u k) * e (E k i) := by
    rw [← m.isRep.mul ms (mα i), ← m.isRep.map_sub (Graded.mul_mem' ms (mα i)) (mβ i), ← (sum mu _).2, ← m.isRep.add (me i) (sum mu _).1, d.eq]; rfl
  replace eq (i) := congr(ρ $(eq i) (ξ i))
  simp only [map_sub ρ, map_add, map_sum, map_mul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply] at eq
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, rowOf_apply, map_sum, ← Finset.sum_sub_distrib, eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact add_mem_sup (sum_mem fun i _ => mem_iSup_of_mem i ⟨_, u.part_le (h.1 i trivial), rfl⟩)
    (sum_mem fun k _ => by rw [← map_sum, ← rowOf_apply]; exact u.bot (const.mem (π ..).2 T) _ (h.2 k trivial))

end PointValueData
end FormsAsCovers.Blur.ModuleRanks.Fixed
